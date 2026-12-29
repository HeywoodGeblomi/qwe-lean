#!/usr/bin/env bash
# Full second-kernel replay for qwe-lean.
# Kernel 1: lake env leanchecker --fresh
# Kernel 2: bundled leanexport (lean4export) piped into nanoda_bin
# Also audits the eight A32Certs native_decide theorems (not kernel-checked).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$ROOT"

RUN_LEANCHECKER="${RUN_LEANCHECKER:-true}"
RUN_NANODA="${RUN_NANODA:-true}"
LOGDIR="${LOGDIR:-$ROOT/second-kernel-logs}"
REPORT="${REPORT:-$ROOT/REPORT.md}"
mkdir -p "$LOGDIR"

# Keep peak RSS measurable and avoid Mathlib-scale parallel replay OOMs.
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"

utc_now() { date -u +"%Y-%m-%dT%H:%M:%SZ"; }

measure() {
  local label="$1" logfile="$2"
  shift 2
  if [[ "${1:-}" == "--" ]]; then shift; fi
  set +e
  python3 "$ROOT/scripts/measure_cmd.py" "$logfile" "$LOGDIR/metrics.tsv" "$label" -- "$@"
  local rc=$?
  set -e
  return "$rc"
}

append_metric_note() {
  printf '%s\n' "$1" >>"$LOGDIR/notes.txt"
}

resolve_export_bin() {
  local bin=""
  bin="$(elan which leanexport 2>/dev/null || true)"
  if [[ -n "$bin" && -x "$bin" ]]; then
    echo "$bin"
    return 0
  fi
  bin="$(elan which lean4export 2>/dev/null || true)"
  if [[ -n "$bin" && -x "$bin" ]]; then
    echo "$bin"
    return 0
  fi
  return 1
}

resolve_nanoda_bin() {
  local bin=""
  bin="$(elan which nanoda_bin 2>/dev/null || true)"
  if [[ -n "$bin" && -x "$bin" ]]; then
    echo "$bin"
    return 0
  fi
  return 1
}

# Lean v4.36.0-rc2 ships leanexport (lean4export, merged into core in v4.35.0)
# and nanoda_bin built from ammkrn/nanoda_lib 4c544ed4099c8227f07d5de77ad1e69fb0740a27.
# Fallbacks rebuild those same tools if a runner image is missing the bundle.
install_fallback_tools() {
  local toolchain
  toolchain="$(tr -d '[:space:]' < lean-toolchain | cut -d: -f2)"
  if ! resolve_export_bin >/dev/null; then
    echo "Bundled leanexport/lean4export missing; building leanprover/lean4export"
    rm -rf "$ROOT/_lean4export"
    git clone https://github.com/leanprover/lean4export.git "$ROOT/_lean4export"
    (
      cd "$ROOT/_lean4export"
      git config advice.detachedHead false
      if git rev-parse --verify --quiet "refs/tags/$toolchain" >/dev/null; then
        git checkout "$toolchain"
      elif git rev-parse --verify --quiet "refs/tags/v4.36.0-rc1" >/dev/null; then
        echo "lean4export has no tag $toolchain; using v4.36.0-rc1"
        git checkout v4.36.0-rc1
      else
        echo "lean4export has no usable tag for $toolchain" >&2
        exit 1
      fi
      cp "$ROOT/lean-toolchain" .
      lake build
    )
  fi
  if ! resolve_nanoda_bin >/dev/null; then
    echo "Bundled nanoda_bin missing; building ammkrn/nanoda_lib at the Lean v4.36.0-rc2 pin"
    if ! command -v cargo >/dev/null 2>&1; then
      curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --default-toolchain stable --profile minimal
      # shellcheck source=/dev/null
      source "$HOME/.cargo/env"
    fi
    rm -rf "$ROOT/_nanoda_lib"
    git clone https://github.com/ammkrn/nanoda_lib.git "$ROOT/_nanoda_lib"
    (
      cd "$ROOT/_nanoda_lib"
      git checkout 4c544ed4099c8227f07d5de77ad1e69fb0740a27
      cargo build --release --locked
    )
  fi
}

EXPORT_FALLBACK="$ROOT/_lean4export/.lake/build/bin/lean4export"
NANODA_FALLBACK="$ROOT/_nanoda_lib/target/release/nanoda_bin"

export_bin() {
  if resolve_export_bin; then
    return 0
  fi
  if [[ -x "$EXPORT_FALLBACK" ]]; then
    echo "$EXPORT_FALLBACK"
    return 0
  fi
  return 1
}

nanoda_bin() {
  if resolve_nanoda_bin; then
    return 0
  fi
  if [[ -x "$NANODA_FALLBACK" ]]; then
    echo "$NANODA_FALLBACK"
    return 0
  fi
  return 1
}

# --fresh accepts exactly one module. Libraries without an umbrella module are
# checked one concrete module at a time.
LEANCHECKER_MODULES=(
  QWE
  A32Kernel
  A32Cert.Check
  A32Cert.Data
  A32Certs.KernelCore
  A32Certs.Negative
  A32Certs.best646
  A32Certs.ktl5k3_7
  A32Certs.r2l5k3_9
  A32Certs.r2l5k3_10
  A32Certs.r2l5k3_11
  A32Certs.te646a
  A32Certs.te646b
  QWE.Pruning.A32Results
  SideBySideGeomBound
)

# Kernel-checked closure exported to nanoda. The seven native_decide cert
# modules are excluded so strict nanoda never sees those generated axioms.
NANODA_MODULES=(
  QWE
  A32Kernel
  A32Cert.Check
  A32Cert.Data
  A32Certs.KernelCore
  A32Certs.Negative
  QWE.Pruning.A32Results
  SideBySideGeomBound
)

: >"$LOGDIR/metrics.tsv"
: >"$LOGDIR/notes.txt"
FAIL=0
LEANCHECKER_STATUS="SKIPPED"
NANODA_STATUS="SKIPPED"
AUDIT_STATUS="SKIPPED"
NANODA_DECLS=""
EXPORT_BIN_PATH=""
NANODA_BIN_PATH=""
TOOLCHAIN="$(tr -d '[:space:]' < lean-toolchain)"

echo "second-kernel replay start $(utc_now)"
echo "toolchain: $TOOLCHAIN"
echo "LEAN_NUM_THREADS=$LEAN_NUM_THREADS"
free -h || true
df -h / /mnt || true

# --- axiom / native_decide trust-boundary audit (always) ---
echo "::group::native_decide trust-boundary audit"
measure "axiom-audit" "$LOGDIR/axiom-audit.txt" -- \
  lake env lean scripts/SecondKernelAxiomAudit.lean || true
audit_lean_rc=0
if ! grep -q '^second-kernel audit: kernel_checked_declarations=' "$LOGDIR/axiom-audit.txt"; then
  audit_lean_rc=1
fi
# measure_cmd.py prints the metric line; recover the Lean exit from metrics.
audit_lean_rc="$(awk -F'\t' '$1=="axiom-audit" {print $2}' "$LOGDIR/metrics.tsv" | tail -1)"
set +e
python3 scripts/check_second_kernel_audit.py \
  "$LOGDIR/axiom-audit.txt" "${audit_lean_rc:-1}" \
  --json "$LOGDIR/axiom-audit-verdict.json" \
  | tee "$LOGDIR/axiom-audit-check.txt"
audit_check_rc=${PIPESTATUS[0]}
set -e
if [[ "${audit_lean_rc:-1}" -eq 0 && "$audit_check_rc" -eq 0 ]]; then
  AUDIT_STATUS="PASS"
else
  AUDIT_STATUS="FAIL"
  FAIL=1
fi
echo "::endgroup::"

# --- Kernel 1: leanchecker --fresh ---
if [[ "$RUN_LEANCHECKER" == "true" ]]; then
  echo "::group::leanchecker --fresh"
  LEANCHECKER_STATUS="PASS"
  lake env bash -c 'command -v leanchecker; leanchecker --help' \
    >"$LOGDIR/leanchecker-help.txt" 2>&1 || true
  for mod in "${LEANCHECKER_MODULES[@]}"; do
    echo "leanchecker --fresh $mod"
    if ! measure "leanchecker-fresh:$mod" "$LOGDIR/leanchecker-${mod}.txt" -- \
      lake env leanchecker --fresh "$mod"; then
      LEANCHECKER_STATUS="FAIL"
      FAIL=1
    fi
  done
  echo "::endgroup::"
else
  append_metric_note "leanchecker skipped by workflow input"
fi

# --- Kernel 2: lean4export / leanexport | nanoda ---
if [[ "$RUN_NANODA" == "true" ]]; then
  echo "::group::lean4export + nanoda"
  NANODA_STATUS="PASS"
  install_fallback_tools
  EXPORT_BIN_PATH="$(export_bin)"
  NANODA_BIN_PATH="$(nanoda_bin)"
  echo "export binary: $EXPORT_BIN_PATH"
  echo "nanoda binary: $NANODA_BIN_PATH"
  {
    echo "toolchain=$TOOLCHAIN"
    echo "export_bin=$EXPORT_BIN_PATH"
    echo "nanoda_bin=$NANODA_BIN_PATH"
    "$NANODA_BIN_PATH" --help 2>&1 | head -20 || true
  } >"$LOGDIR/second-kernel-tools.txt"

  # Match Lean's own nanoda test: sorryAx is exported but unused, so an
  # unpermitted unused axiom must not be fatal. Used unpermitted axioms fail.
  cat >"$LOGDIR/nanoda-config.json" <<'EOF'
{
  "use_stdin": true,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": false,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_success_message": true
}
EOF

  # Direct pipe: no multi-GB NDJSON on disk next to the 32 GiB swapfile.
  ulimit -s unlimited || true
  set +e
  measure "nanoda-kernel-closure" "$LOGDIR/nanoda.txt" -- \
    bash -c '
      set -euo pipefail
      export_bin="$1"; shift
      nanoda_bin="$1"; shift
      config="$1"; shift
      lake env "$export_bin" "$@" | "$nanoda_bin" "$config"
    ' bash "$EXPORT_BIN_PATH" "$NANODA_BIN_PATH" "$LOGDIR/nanoda-config.json" \
      "${NANODA_MODULES[@]}"
  nanoda_rc=$?
  set -e

  NANODA_DECLS="$(grep -Eo 'Checked [0-9]+ declarations with no errors' "$LOGDIR/nanoda.txt" | tail -1 | awk '{print $2}')"
  if [[ "$nanoda_rc" -ne 0 ]]; then
    NANODA_STATUS="FAIL"
    FAIL=1
  fi
  if [[ -z "${NANODA_DECLS}" || "${NANODA_DECLS}" == "0" ]]; then
    NANODA_STATUS="FAIL"
    FAIL=1
    append_metric_note "nanoda reported no checked declarations (empty/truncated export is not a pass)"
  fi
  if grep -E 'native_decide|Lean\.ofReduceBool|ofReduceBool' "$LOGDIR/nanoda.txt" >/dev/null; then
    NANODA_STATUS="FAIL"
    FAIL=1
    append_metric_note "nanoda output mentions native_decide or Lean.ofReduceBool"
  fi
  echo "::endgroup::"
else
  append_metric_note "nanoda skipped by workflow input"
fi

OVERALL="PASS"
if [[ "$FAIL" -ne 0 ]]; then
  OVERALL="FAIL"
fi

python3 - "$REPORT" "$LOGDIR" "$OVERALL" "$AUDIT_STATUS" "$LEANCHECKER_STATUS" \
  "$NANODA_STATUS" "$TOOLCHAIN" "$EXPORT_BIN_PATH" "$NANODA_BIN_PATH" \
  "${NANODA_DECLS:-}" "$RUN_LEANCHECKER" "$RUN_NANODA" <<'PY'
import csv, json, os, sys, datetime
(report, logdir, overall, audit, k1, k2, toolchain, export_bin, nanoda_bin,
 nanoda_decls, run_k1, run_k2) = sys.argv[1:]

def read(path):
    try:
        with open(path, encoding="utf-8") as f:
            return f.read()
    except OSError:
        return ""

metrics = []
mp = os.path.join(logdir, "metrics.tsv")
if os.path.exists(mp):
    with open(mp, encoding="utf-8") as f:
        for row in csv.reader(f, delimiter="\t"):
            if len(row) >= 4:
                metrics.append(row)

verdict = {}
vp = os.path.join(logdir, "axiom-audit-verdict.json")
if os.path.exists(vp):
    with open(vp, encoding="utf-8") as f:
        verdict = json.load(f)

notes = read(os.path.join(logdir, "notes.txt")).strip()
now = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

lines = []
lines.append("# Second-kernel replay report")
lines.append("")
lines.append(f"**Overall: {overall}**")
lines.append("")
lines.append(f"- Generated: `{now}`")
lines.append(f"- Toolchain: `{toolchain}`")
lines.append(f"- Trust-boundary audit: **{audit}**")
lines.append(f"- Kernel 1 (`leanchecker --fresh`): **{k1}** (requested={run_k1})")
lines.append(f"- Kernel 2 (`lean4export`/`leanexport` + `nanoda_bin`): **{k2}** (requested={run_k2})")
if export_bin:
    lines.append(f"- Export binary: `{export_bin}`")
if nanoda_bin:
    lines.append(f"- nanoda binary: `{nanoda_bin}`")
if nanoda_decls:
    lines.append(f"- nanoda declarations checked: **{nanoda_decls}**")
lines.append("")
lines.append("## Kernel-checked axiom audit")
lines.append("")
if verdict:
    lines.append(f"- Kernel-checked declarations: {verdict.get('kernel_checked_declarations')}")
    lines.append(f"- Union of axioms: `{verdict.get('kernel_checked_union_of_axioms')}`")
    lines.append(f"- `sorryAx` dependents: {verdict.get('sorryAx')}")
    lines.append(f"- `Lean.ofReduceBool` dependents: {verdict.get('Lean.ofReduceBool')}")
    lines.append(f"- `Lean.trustCompiler` dependents: {verdict.get('Lean.trustCompiler')}")
    lines.append(f"- `native_decide` dependents in kernel-checked set: {verdict.get('native_decide_in_kernel_checked')}")
    lines.append(f"- Dependents outside the 8-theorem quarantine: {verdict.get('dependents_outside_quarantine')}")
else:
    lines.append("Audit verdict JSON was not produced.")
lines.append("")
lines.append("## `native_decide` trust boundary")
lines.append("")
lines.append("Exactly eight theorems in `QWE.Pruning.A32Cert` use generated per-theorem")
lines.append("`native_decide` axioms. They are **not kernel-checked**. Strict nanoda is run")
lines.append("only on the kernel-checked closure, which excludes the seven `A32Certs`")
lines.append("`native_decide` modules.")
lines.append("")
lines.append("| Theorem | Kernel-checked | Extra axioms |")
lines.append("| --- | --- | --- |")
for t in verdict.get("native_decide_theorems") or []:
    extra = ", ".join(t.get("allowed_extra_axioms") or [])
    lines.append(f"| `{t.get('declaration')}` | no (`trusted_native`) | `{extra}` |")
lines.append("")
lines.append("## Timing and peak RSS")
lines.append("")
lines.append("| Step | Exit | Elapsed (s) | Peak RSS (KiB) |")
lines.append("| --- | ---: | ---: | ---: |")
for label, rc, elapsed, rss in metrics:
    lines.append(f"| `{label}` | {rc} | {elapsed} | {rss} |")
lines.append("")
if notes:
    lines.append("## Notes")
    lines.append("")
    lines.append(notes)
    lines.append("")
lines.append("## Scope")
lines.append("")
lines.append("- Built libraries/tools: `QWE`, `A32Kernel`, `A32Cert`, `A32Certs`,")
lines.append("  `QWE.Pruning.A32Results`, `SideBySideGeomBound`, `a32check`.")
lines.append("- `leanchecker --fresh` is per module because `--fresh` accepts one module.")
lines.append("- nanoda permitted axioms: `propext`, `Classical.choice`, `Quot.sound`.")
lines.append("- A nanoda run that checks 0 declarations is a failure.")
lines.append("- The kernel-checked export is piped to `nanoda_bin` (`ulimit -s unlimited`).")
lines.append("")

text = "\n".join(lines) + "\n"
with open(report, "w", encoding="utf-8") as f:
    f.write(text)
print(text)
PY

echo "second-kernel replay end $(utc_now) overall=$OVERALL"
if [[ "$OVERALL" != "PASS" ]]; then
  exit 1
fi
