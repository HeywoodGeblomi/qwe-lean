import QWE.Pruning.A32Code
import A32Kernel

/-!
# Kernel certificates that seven lists are A(32,12,15) codes of size 646

`isCode_card_of_rows` is kernel-checked. Each `*_isCode` / `*_card` theorem feeds it
Bool facts proved by `decide +kernel` in `A32Kernel` (one pair-row at a time, the
same split used by HeywoodGeblomi/cw-lean). No `native_decide`.

`certified_of_check` is the kernel reduction from `check M r = true` to "maximal,
and no improving exchange that removes at most `r` words". Nothing proved here
supplies that hypothesis.

The missing pieces are the candidate-pool scan and the exchange search inside
`check`. Both are too large for one kernel reduction, and the natural
certificates are too big as well:

* Replaying the scan (every 32-bit mask, or every weight-15 word) is a search of
  `C(32,15) = 565722720` words. A conflict-pruned backtrack for radius 0 already
  visits about `2.6·10^7` nodes.
* A cover of the weight-15 words by 10-subsets of codewords (each such block is
  an `O(1)` popcount check, and containment proves a conflict) still took about
  `3·10^5` blocks to reach 93% of the space. A disjoint decision tree with the
  same one-codeword test passed `7·10^5` leaves at 15% coverage.
* Radius 4 needs five simultaneous conflicts. Any set that forces five conflicts
  has size at least 12, so it covers at most `C(20,3) = 1140` weight-15 words.
  A perfect packing would already need `C(32,15) / 1140 = 496247` blocks, before
  the exchange DFS on a pool of about 2700 words.

`A32Certs` still has `native_decide` proofs of `check M r = true`. Those modules
are not imported here, and they are not part of the kernel axiom check.
-/

namespace QWE.Pruning.A32Results

open QWE.Pruning QWE.Pruning.A32 QWE.Pruning.A32Sound QWE.Pruning.A32Data QWE.Pruning.A32Code

/-- The certified statement for a code list `M` and exchange radius `r`. -/
def Certified (M : List ℕ) (r : ℕ) : Prop :=
  IsCode (codeOf M) ∧ (codeOf M).card = 646 ∧ IsMaximal (codeOf M) ∧
    ¬ ∃ R I, IsImprovingExchange (codeOf M) R I r

/-- Kernel-checked reduction to `check M r = true`. -/
theorem certified_of_check (M : List ℕ) (r : ℕ) (h : A32Check.check M r = true)
    (hl : M.length = 646) : Certified M r :=
  ⟨(check_sound M r h).1, (check_card M r h).trans hl, check_maximal M r h, (check_sound M r h).2⟩

private theorem codeCard (M : List ℕ) (hw : A32Rows.wordsOK M = true) (hp : A32Rows.pairsOK M = true)
    (hlen : M.length = 646) : IsCode (codeOf M) ∧ (codeOf M).card = 646 :=
  let h := isCode_card_of_rows hw hp
  ⟨h.1, h.2.trans hlen⟩

theorem best646_isCode : IsCode (codeOf best646) :=
  (codeCard best646 A32Kernel.best646.words A32Kernel.best646.pairs A32Kernel.best646.length_eq).1

theorem best646_card : (codeOf best646).card = 646 :=
  (codeCard best646 A32Kernel.best646.words A32Kernel.best646.pairs A32Kernel.best646.length_eq).2

theorem ktl5k3_7_isCode : IsCode (codeOf ktl5k3_7) :=
  (codeCard ktl5k3_7 A32Kernel.ktl5k3_7.words A32Kernel.ktl5k3_7.pairs A32Kernel.ktl5k3_7.length_eq).1

theorem ktl5k3_7_card : (codeOf ktl5k3_7).card = 646 :=
  (codeCard ktl5k3_7 A32Kernel.ktl5k3_7.words A32Kernel.ktl5k3_7.pairs A32Kernel.ktl5k3_7.length_eq).2

theorem r2l5k3_9_isCode : IsCode (codeOf r2l5k3_9) :=
  (codeCard r2l5k3_9 A32Kernel.r2l5k3_9.words A32Kernel.r2l5k3_9.pairs A32Kernel.r2l5k3_9.length_eq).1

theorem r2l5k3_9_card : (codeOf r2l5k3_9).card = 646 :=
  (codeCard r2l5k3_9 A32Kernel.r2l5k3_9.words A32Kernel.r2l5k3_9.pairs A32Kernel.r2l5k3_9.length_eq).2

theorem r2l5k3_10_isCode : IsCode (codeOf r2l5k3_10) :=
  (codeCard r2l5k3_10 A32Kernel.r2l5k3_10.words A32Kernel.r2l5k3_10.pairs
    A32Kernel.r2l5k3_10.length_eq).1

theorem r2l5k3_10_card : (codeOf r2l5k3_10).card = 646 :=
  (codeCard r2l5k3_10 A32Kernel.r2l5k3_10.words A32Kernel.r2l5k3_10.pairs
    A32Kernel.r2l5k3_10.length_eq).2

theorem r2l5k3_11_isCode : IsCode (codeOf r2l5k3_11) :=
  (codeCard r2l5k3_11 A32Kernel.r2l5k3_11.words A32Kernel.r2l5k3_11.pairs
    A32Kernel.r2l5k3_11.length_eq).1

theorem r2l5k3_11_card : (codeOf r2l5k3_11).card = 646 :=
  (codeCard r2l5k3_11 A32Kernel.r2l5k3_11.words A32Kernel.r2l5k3_11.pairs
    A32Kernel.r2l5k3_11.length_eq).2

theorem te646a_isCode : IsCode (codeOf te646a) :=
  (codeCard te646a A32Kernel.te646a.words A32Kernel.te646a.pairs A32Kernel.te646a.length_eq).1

theorem te646a_card : (codeOf te646a).card = 646 :=
  (codeCard te646a A32Kernel.te646a.words A32Kernel.te646a.pairs A32Kernel.te646a.length_eq).2

theorem te646b_isCode : IsCode (codeOf te646b) :=
  (codeCard te646b A32Kernel.te646b.words A32Kernel.te646b.pairs A32Kernel.te646b.length_eq).1

theorem te646b_card : (codeOf te646b).card = 646 :=
  (codeCard te646b A32Kernel.te646b.words A32Kernel.te646b.pairs A32Kernel.te646b.length_eq).2

end QWE.Pruning.A32Results
