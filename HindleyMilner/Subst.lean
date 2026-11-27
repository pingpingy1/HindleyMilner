import HindleyMilner.Basic

def Subst := List (String × Ty)

instance : HAppend Subst Subst Subst where
  hAppend S₁ S₂ := List.append S₁ S₂

def Subst.vars (S : Subst) : List String := S.flatMap (fun p => p.1 :: p.2.fv)

def Subst.lookup : Subst → String → Option Ty
  | [], _ => none
  | (y, t) :: rest, x =>
    if y == x then some t else Subst.lookup rest x

def Subst.apply (S : Subst) (t : Ty) : Ty :=
  match S with
  | [] => t
  | (x, t') :: rest => Subst.apply rest (t.subst x t')

example : Subst.lookup ([("x", Ty.var "y"), ("y", Ty.iot)] : Subst) "x" =
    some (Ty.var "y") := by
  rfl

example : Subst.apply [("x", Ty.var "y"), ("y", Ty.iot)] (Ty.var "x") = Ty.iot := by
  simp [Subst.apply, Ty.subst]

theorem Subst.composition (S₁ : Subst) (S₂ : Subst)
  : ∀ t : Ty, (S₁ ++ S₂).apply t = S₂.apply (S₁.apply t) := by
  induction S₁ generalizing S₂ with
  | nil =>
    intro t
    simp [Subst.apply]
    change S₂.apply t = S₂.apply t
    rfl
  | cons h rest ih =>
    intro t
    let (x, tx) := h
    let rest : Subst := rest
    let lhs : Subst := (x, tx) :: (rest ++ S₂)
    let rhs : Subst := (x, tx) :: rest
    change lhs.apply t = S₂.apply (rhs.apply t)
    simp [lhs, rhs, Subst.apply]
    exact ih S₂ (t.subst x tx)

def Subst.apply_env (S : Subst) (Γ : Env) : Env :=
  List.map (fun (x, ⟨l, t⟩) => (x, ⟨l, S.apply t⟩)) Γ

def Subst.fixesOutside (S : Subst) (xs : List String) : Prop :=
  ∀ x : String, x ∉ xs → S.apply (.var x) = .var x

def isInstantiation (s : Scheme) (t : Ty) : Prop :=
  ∃ S : Subst, S.fixesOutside s.bound ∧ S.apply s.body = t

def Expr.hasType (e : Expr) (Γ : Env) (t : Ty) : Prop :=
  match e with
  | .nat _ => t == .iot
  | .var x =>
    match Γ.fetch x with
    | none => false
    | some s => isInstantiation s t
  | .lam x body =>
    match t with
    | .arr t₁ t₂ => body.hasType ((x, ⟨[], t₁⟩) :: Γ) t₂
    | _ => false
  | .app f a =>
    ∃ t' : Ty, f.hasType Γ (.arr t' t) ∧ a.hasType Γ t'
  | .letE x xe body =>
    ∃ t' : Ty, xe.hasType Γ t' ∧ body.hasType ((x, t'.generalize Γ) :: Γ) t

theorem Subst.apply_nil (t : Ty) : Subst.apply [] t = t := rfl

theorem Subst.apply_append (S S' : Subst) (t : Ty) :
    (S ++ S').apply t = S'.apply (S.apply t) := by sorry

theorem Subst.apply_arr (S : Subst) (a b : Ty) :
    S.apply (.arr a b) = .arr (S.apply a) (S.apply b) := by sorry

theorem Subst.apply_iot (S : Subst) : S.apply .iot = .iot := by sorry

theorem Subst.apply_congr (S S' : Subst) (t : Ty)
    (h : ∀ x ∈ t.fv, S.apply (.var x) = S'.apply (.var x)) :
    S.apply t = S'.apply t := by sorry

/-- Restricting a substitution to `t.fv` doesn't change its action on `t`. -/
theorem Subst.exists_restrict (R : Subst) (t : Ty) :
    ∃ R' : Subst, R'.fixesOutside t.fv ∧ R'.apply t = R.apply t := by sorry

theorem hasType_subst {Γ t} (e : Expr) (U : Subst) (h : e.hasType Γ t) :
    e.hasType (U.apply_env Γ) (U.apply t) := by sorry
