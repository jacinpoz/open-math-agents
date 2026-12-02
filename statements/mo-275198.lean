import Mathlib

/-!
# Diffeomorphisms of $\mathbf R^n$

Source: https://mathoverflow.net/questions/275198
Credit: @jacinpoz

Question, as the source states it: "Let G = Diff₀^c(ℝⁿ), n ≥ 1, be the group of compactly
supported diffeomorphisms isotopic to the identity through compactly supported isotopies. Is
there an example of two nontrivial diffeomorphisms f, g ∈ G such that f cannot be expressed as a
product of up to two conjugates (in G) of g^{±1}?"

The question is open on the source page (no answers). `main` states the positive answer, for
every `n ≥ 1`, which is the reading of "Let G = Diff₀^c(ℝⁿ), n ≥ 1".

Conventions:
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`. Diffeomorphisms are smooth (`C^∞`) with smooth inverse, and
  are taken as elements of the permutation group `Equiv.Perm`, whose product is composition.
* `f ∈ G` means there is a compactly supported smooth isotopy from the identity to `f`: a family
  `H t` of diffeomorphisms, jointly smooth in `(t, x)` together with its inverses, with `H 0 = 1`,
  `H 1 = f`, and one compact set outside which every `H t` is the identity. The isotopy is indexed
  by `t ∈ ℝ` rather than `[0, 1]`; reparametrising by a smooth function that is constant near
  `0` and `1` converts one into the other, so this changes nothing.
* "A product of up to two conjugates of `g^{±1}`" is `h₁ g^a h₁⁻¹ · h₂ g^b h₂⁻¹` with
  `h₁, h₂ ∈ G` and `a, b ∈ {-1, 0, 1}`. The exponent `0` covers products of fewer conjugates.
-/

namespace OMA.S_mo_275198

open scoped ContDiff

/-- `f` lies in `Diff₀^c(ℝⁿ)`: it is the end of a compactly supported smooth isotopy from the
identity, all of whose stages are diffeomorphisms. -/
def InG {n : ℕ} (f : Equiv.Perm (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (H : ℝ → Equiv.Perm (EuclideanSpace ℝ (Fin n))) (K : Set (EuclideanSpace ℝ (Fin n))),
    IsCompact K ∧
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => H p.1 p.2) ∧
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => (H p.1).symm p.2) ∧
    H 0 = 1 ∧ H 1 = f ∧ ∀ t, ∀ x ∉ K, H t x = x

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ f g : Equiv.Perm (EuclideanSpace ℝ (Fin n)), InG f ∧ InG g ∧ f ≠ 1 ∧ g ≠ 1 ∧
        ¬ ∃ (h₁ h₂ : Equiv.Perm (EuclideanSpace ℝ (Fin n))) (a b : ℤ),
          InG h₁ ∧ InG h₂ ∧ |a| ≤ 1 ∧ |b| ≤ 1 ∧
          f = h₁ * g ^ a * h₁⁻¹ * (h₂ * g ^ b * h₂⁻¹) := by
  sorry

end OMA.S_mo_275198
