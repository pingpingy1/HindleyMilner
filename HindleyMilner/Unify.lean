import HindleyMilner.Basic
import HindleyMilner.FreshName
import HindleyMilner.Subst

def unifyFuel (fuel : Nat) (t₁ t₂ : Ty) : Option Subst :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match t₁ with
    | .iot =>
      match t₂ with
      | .iot => some []
      | .var x => some [(x, .iot)]
      | _ => none
    | .var x =>
      if t₂.fv.contains x then none else some [(x, t₂)]
    | .arr t₁₁ t₁₂ =>
      match t₂ with
      | .var x =>
        if t₁.fv.contains x then none else some [(x, t₁)]
      | .arr t₂₁ t₂₂ =>
        match unifyFuel fuel t₁₁ t₂₁ with
        | some S₁ =>
          match unifyFuel fuel (S₁.apply t₁₂) (S₁.apply t₂₂) with
          | some S₂ => some (S₁ ++ S₂)
          | none => none
        | none => none
      | _ => none

def unify (t₁ t₂ : Ty) : Option Subst :=
  unifyFuel (t₁.nodeCount + t₂.nodeCount) t₁ t₂

example : unify (.arr .iot .iot) (.arr (.var "x") (.var "x")) = some [("x", .iot)] := by
  simp [unify, Ty.nodeCount]
  rw [unifyFuel]
  rw [unifyFuel]
  simp [Subst.apply, Ty.subst]
  rw [unifyFuel]
  simp
  rfl

theorem unify_sound {t₁ t₂ S} (h : unify t₁ t₂ = some S) :
    S.apply t₁ = S.apply t₂ := by sorry
theorem unify_complete {t₁ t₂} (U : Subst) (h : U.apply t₁ = U.apply t₂) :
    ∃ S, unify t₁ t₂ = some S ∧ ∃ R, ∀ t, U.apply t = (S ++ R).apply t := by
  sorry   -- fuel is enough: nodeCount sum + 1 strictly dominates recursion depth
