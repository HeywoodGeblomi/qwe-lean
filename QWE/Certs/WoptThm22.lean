module

public import QWE.Certs.Thm22

set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

/-!
# `W_opt(10,3,3) = 5` and `W_opt(12,4,3) = 5`

The lower bound is the non-strict form of Theorem 22, paired with the
weight-4 LP bound `W2 = some 4`. The upper bound is the weight-5 witness
from `lp-cert/frontier/witnesses_table2.json` (qubit 0 first).
-/

@[expose] public section

namespace QWE.Cert
open Quantum Quantum.StabilizerGroup NQubitPauliGroupElement
open scoped Pauli

theorem W_10_3_3 (C : StabilizerCodeWithDistance 10 3 3) :
    5 ≤ codeWeight C.toStabilizerGroup := by
  have h4 : 4 ≤ codeWeight C.toStabilizerGroup :=
    table2_le (by decide) (by decide) (by decide) (by decide) (by decide) C
  by_contra hlt
  have hle : codeWeight C.toStabilizerGroup ≤ 4 := by omega
  have hineq := thm22_weight (w := 4) C (by decide) (by decide)
    (hasGen_of_codeWeight_le _ hle)
  omega

def gens_10_3_3 : List (NQubitPauliGroupElement 10) :=
  [σ[IYIIXIIZYY],
   σ[IZIXZXIZII],
   σ[YIIIYYXIXI],
   σ[XZIZXIIIIX],
   σ[ZIXIXIIYIZ],
   σ[IXZXIIXXII],
   σ[XZIIIYYXII]]

def pres_10_3_3 : StabilizerCode.Presentation 10 3 where
  hk := by decide
  generatorsList := gens_10_3_3
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_10_3_3 : HasCodeDistance pres_10_3_3.toCode 3 :=
  pres_10_3_3.hasCodeDistance_of_decide σ[YXIIIIIXII] (by decide +kernel) (by decide +kernel)

noncomputable def code_10_3_3 : StabilizerCodeWithDistance 10 3 3 where
  toStabilizerCode := pres_10_3_3.toCode
  hasDistance := dist_10_3_3

theorem gensWeight_10_3_3 : ∀ g ∈ gens_10_3_3, weight g ≤ 5 :=
  weight_le_of_wtL (by decide +kernel)

theorem Wopt_10_3_3 : IsWopt 10 3 3 5 :=
  isWopt_of code_10_3_3 (le_of_gens gens_10_3_3 rfl gensWeight_10_3_3) W_10_3_3

theorem W_12_4_3 (C : StabilizerCodeWithDistance 12 4 3) :
    5 ≤ codeWeight C.toStabilizerGroup := by
  have h4 : 4 ≤ codeWeight C.toStabilizerGroup :=
    table2_le (by decide) (by decide) (by decide) (by decide) (by decide) C
  by_contra hlt
  have hle : codeWeight C.toStabilizerGroup ≤ 4 := by omega
  have hineq := thm22_weight (w := 4) C (by decide) (by decide)
    (hasGen_of_codeWeight_le _ hle)
  omega

def gens_12_4_3 : List (NQubitPauliGroupElement 12) :=
  [σ[ZIIIZIZIXYII],
   σ[ZYIIIXIXIIIZ],
   σ[IIZIXIIYZIIY],
   σ[IXIZIIZIIIYY],
   σ[IXZIIZIIZXII],
   σ[YIZIYIIIIIZX],
   σ[IIXIIIXXIZXI],
   σ[IIXYIXIIIIIZ]]

def pres_12_4_3 : StabilizerCode.Presentation 12 4 where
  hk := by decide
  generatorsList := gens_12_4_3
  generators_length := rfl
  generators_phaseZero := by decide +kernel
  generators_independent := by decide +kernel
  generators_commute := by decide +kernel

theorem dist_12_4_3 : HasCodeDistance pres_12_4_3.toCode 3 :=
  pres_12_4_3.hasCodeDistance_of_decide σ[XXIIXIIIIIII] (by decide +kernel) (by decide +kernel)

noncomputable def code_12_4_3 : StabilizerCodeWithDistance 12 4 3 where
  toStabilizerCode := pres_12_4_3.toCode
  hasDistance := dist_12_4_3

theorem gensWeight_12_4_3 : ∀ g ∈ gens_12_4_3, weight g ≤ 5 :=
  weight_le_of_wtL (by decide +kernel)

theorem Wopt_12_4_3 : IsWopt 12 4 3 5 :=
  isWopt_of code_12_4_3 (le_of_gens gens_12_4_3 rfl gensWeight_12_4_3) W_12_4_3

end QWE.Cert
