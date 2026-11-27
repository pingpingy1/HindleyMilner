import HindleyMilner.Basic
import HindleyMilner.FreshName
import HindleyMilner.Unify
import HindleyMilner.Subst

def infer (Γ : Env) (e : Expr) (names : List String) :
    Option (Ty × Subst × List String) :=
  match e with
  | .nat _ => some (.iot, [], names)
  | .var x =>
    match Γ.fetch x with
    | none => none
    | some s => let (t, n') := s.free_inst names; some (t, [], n')
  | .lam x body =>
    let a := freshName names
    match infer ((x, ⟨[], .var a⟩) :: Γ) body (a :: names) with
    | some (t, S, n') => some (.arr (S.apply (.var a)) t, S, n')
    | none => none
  | .app f arg =>
    match infer Γ f names with
    | some (t₁, S₁, n₁) =>
      match infer (S₁.apply_env Γ) arg n₁ with
      | some (t₂, S₂, n₂) =>
        let b := freshName n₂
        match unify (S₂.apply t₁) (.arr t₂ (.var b)) with
        | some S₃ => some (S₃.apply (.var b), S₁ ++ S₂ ++ S₃, b :: n₂)
        | none => none
      | none => none
    | none => none
  | .letE x xe body =>
    match infer Γ xe names with
    | some (t₁, S₁, n₁) =>
      let Γ₁ := S₁.apply_env Γ
      match infer ((x, t₁.generalize Γ₁) :: Γ₁) body n₁ with
      | some (t₂, S₂, n₂) => some (t₂, S₁ ++ S₂, n₂)
      | none => none
    | none => none

theorem infer_sound (Γ : Env) (e : Expr) (S : Subst) (t : Ty) (names names' : List String)
  (hΓ : Γ.vars ⊆ names) (h : infer Γ e names = some (t, S, names')) :
  e.hasType (S.apply_env Γ) t := by
  induction e generalizing Γ S t with
  | nat n =>
    simp [infer] at h
    have ⟨ht, hSn⟩ := h
    subst t
    have ⟨hS, hn⟩ := Prod.ext_iff.mp hSn
    simp at hS
    simp at hn
    subst S names'
    unfold Expr.hasType
    rfl
  | _ => sorry

theorem infer_complete (Γ : Env) (e : Expr) (U : Subst) (names : List String) (t' : Ty) (hΓ : Γ.vars ⊆ names)
    (h : e.hasType (U.apply_env Γ) t') :
    ∃ t S names' R,
      infer Γ e names = some (t, S, names') ∧
      (∀ x ∈ Γ.fv, U.apply (.var x) = (S ++ R).apply (.var x)) ∧
      t' = R.apply t := by sorry
