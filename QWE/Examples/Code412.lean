module

public import Mathlib.Tactic
public import QEC.Stabilizer.Foundations.BinarySymplectic.CheckMatrixDecidable
public import QEC.Stabilizer.Foundations.PauliGroup.Commutation
public import QEC.Stabilizer.Foundations.PauliGroup.Notation
public import QEC.Stabilizer.Framework.Symplectic.DistanceDecide
public import QEC.Stabilizer.Framework.Symplectic.Presentation
public import QWE.Weight3
public import QWE.Enumerator.Stabilizer

/-!
# Tightness of the weight-3 rate bound: the `[[4, 1, 2; 3]]` code (Lemma 18)

Stabilizer group `⟨XXXI, IYYY, ZIZZ⟩` from arXiv:2601.19848, Lemma 18, built by
QECLean's *decide route* (same pattern as QECLean's `CSS_4_1_2`). Everything in
this file is **proved** (no `sorry`): the code, its distance 2, and that it has a
generating set of weight `≤ 3`. So `k/n = 1/4` is attained and
`weight3_characterization`'s bound cannot be improved.
-/

@[expose] public section

namespace QWE.Code412
open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement
open scoped Pauli

def g1 : NQubitPauliGroupElement 4 := σ[XXXI]
def g2 : NQubitPauliGroupElement 4 := σ[IYYY]
def g3 : NQubitPauliGroupElement 4 := σ[ZIZZ]

def generatorsList : List (NQubitPauliGroupElement 4) := [g1, g2, g3]

def presentation : StabilizerCode.Presentation 4 1 where
  hk := by decide
  generatorsList := generatorsList
  generators_length := rfl
  generators_phaseZero := by decide
  generators_independent := by decide
  generators_commute := by decide

noncomputable def stabilizerCode : StabilizerCode 4 1 := presentation.toCode

/-- `IIXX` commutes with all three generators and is not a stabilizer (found by
exhaustive search; checked here by `decide`). -/
def minWeightLogical : NQubitPauliGroupElement 4 := σ[IIXX]

theorem code_has_distance_two : HasCodeDistance stabilizerCode 2 :=
  presentation.hasCodeDistance_of_decide minWeightLogical (by decide +kernel) (by decide +kernel)

noncomputable def code : StabilizerCodeWithDistance 4 1 2 where
  toStabilizerCode := stabilizerCode
  hasDistance := code_has_distance_two

theorem generators_weight : ∀ g ∈ generatorsList, weight g ≤ 3 := by decide +kernel

/-- **Lemma 18 — proved.** -/
theorem hasGenerators_weight3 : HasGeneratorsOfWeightLE code.toStabilizerGroup 3 :=
  ⟨NQubitPauliGroupElement.listToSet generatorsList, rfl,
    fun g hg => generators_weight g hg⟩

/-- **Lemma 18 — proved.** The rate bound `4k ≤ n` of Theorem 12 is attained. -/
theorem exists_412_weight3 :
    ∃ C : StabilizerCodeWithDistance 4 1 2, HasGeneratorsOfWeightLE C.toStabilizerGroup 3 :=
  ⟨code, hasGenerators_weight3⟩

end QWE.Code412
