import HindleyMilner.Basic
import HindleyMilner.Unify
import HindleyMilner.Infer
import HindleyMilner.Subst

def principalScheme (e : Expr) : Option Scheme :=
  match infer [] e [] with
  | some (t, _, _) => t.generalize []
  | none => none

theorem principality (e : Expr) (t : Ty) (s : Scheme) (h : principalScheme e = some s) :
    e.hasType [] t ↔ isInstantiation s t := by
  -- Unpack `principalScheme e = some s`: inference must succeed with some `(t₀, S, n)`
  -- and generalize `t₀` in the empty environment to produce `s`.
  unfold principalScheme at h
  cases heq : infer [] e [] with
  | none =>
    simp [heq] at h
  | some res =>
    rcases res with ⟨t₀, S, n⟩
    simp [heq] at h
    have hs : s = t₀.generalize [] := h.symm
    have hbound : s.bound = t₀.fv := by
      simp [hs, Ty.generalize, Env.fv]
    have hbody : s.body = t₀ := by
      simp [hs, Ty.generalize]
    have hEnvVars : Env.vars [] ⊆ [] := by
      simp [Env.vars]
    constructor
    · -- (→) Completeness: any valid type `t` of `e` is an instantiation of `s`.
      intro ht
      have ht' : e.hasType (Subst.apply_env [] []) t := by
        simpa [Subst.apply_env] using ht
      -- By completeness of `infer`, `t` is obtained from the inferred type `t₁` by some `R`.
      obtain ⟨t₁, S₁, n₁, R, hinf, _, hR⟩ :=
        infer_complete [] e [] [] t hEnvVars ht'
      -- Since `infer` is a function, `t₁` must equal `t₀`.
      have ht₀ : t₀ = t₁ := by
        rw [heq] at hinf
        exact (Prod.mk.inj (Option.some.inj hinf)).1
      -- Restrict `R` to `t₀.fv` so it fixes all variables outside `s.bound`.
      obtain ⟨R', hfix, hR'⟩ := Subst.exists_restrict R t₀
      refine ⟨R', ?_, ?_⟩
      · rw [hbound]
        exact hfix
      · calc
          R'.apply s.body = R'.apply t₀ := by rw [hbody]
          _ = R.apply t₀ := hR'
          _ = R.apply t₁ := by rw [ht₀]
          _ = t := hR.symm
    · -- (←) Soundness: any instantiation `t` of `s` is a valid type of `e`.
      intro ⟨S', _, hS'⟩
      -- By soundness of `infer`, `e` has type `t₀` in the empty environment.
      have ht₀ : e.hasType [] t₀ := by
        have hsound := infer_sound [] e S t₀ [] n hEnvVars heq
        simpa [Subst.apply_env] using hsound
      -- Applying the instantiation substitution `S'` preserves typing.
      have hsubst : e.hasType [] (S'.apply t₀) := by
        have h' := hasType_subst e S' ht₀
        simpa [Subst.apply_env] using h'
      -- Since `S'.apply t₀ = S'.apply s.body = t`, we conclude `e.hasType [] t`.
      rw [hbody] at hS'
      rw [← hS']
      exact hsubst
