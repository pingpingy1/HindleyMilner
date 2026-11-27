import HindleyMilner.FreshName

inductive Ty where
  | iot : Ty
  | var : String → Ty
  | arr : Ty → Ty → Ty
  deriving DecidableEq, Repr

inductive Expr where
  | var : String → Expr
  | nat : Nat → Expr
  | lam : String → Expr → Expr
  | app : Expr → Expr → Expr
  | letE : String → Expr → Expr → Expr
  deriving Repr

structure Scheme where
  bound : List String
  body : Ty
  deriving Repr

def Ty.fv : Ty → List String
  | .iot => []
  | .var x => [x]
  | .arr t₁ t₂ => t₁.fv ++ t₂.fv

def Scheme.fv (s : Scheme) : List String :=
  s.body.fv.removeAll s.bound

def Ty.subst (t : Ty) (x : String) (incoming : Ty) : Ty :=
  match t with
  | .iot => .iot
  | .var y => if y == x then incoming else t
  | .arr t₁ t₂ => .arr (t₁.subst x incoming) (t₂.subst x incoming)

example : (Ty.arr (.var "x") (.var "x")).subst "x" .iot = .arr .iot .iot := by
  unfold Ty.subst
  unfold Ty.subst
  constructor

def Env := List (String × Scheme)

def Env.fv (Γ : Env) : List String :=
  Γ.flatMap (fun entry => entry.2.fv)

def Env.fetch (Γ : Env) (x : String) : Option Scheme :=
  match Γ with
  | [] => none
  | (y, s) :: rest => if y == x then some s else Env.fetch rest x

def Ty.generalize (t : Ty) (Γ : Env) : Scheme :=
  ⟨t.fv.removeAll Γ.fv, t⟩

def Ty.nodeCount : Ty → Nat
  | .iot => 1
  | .var _ => 1
  | .arr t₁ t₂ => 1 + t₁.nodeCount + t₂.nodeCount

def instGo : List String → Ty → List String → Ty × List String
  | [], t, used => (t, used)
  | b :: bs, t, used =>
    let n := freshName used
    instGo bs (t.subst b (.var n)) (n :: used)

def Scheme.free_inst (s : Scheme) (names : List String) : Ty × List String :=
  instGo s.bound s.body (names ++ s.bound ++ s.body.fv)

def Scheme.vars (s : Scheme) : List String := s.bound ++ s.body.fv
def Env.vars (Γ : Env) : List String := Γ.flatMap (fun e => e.2.vars)
