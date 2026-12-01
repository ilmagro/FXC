{-# OPTIONS --cubical-compatible --safe #-}
{-# OPTIONS -WnoUnsupportedIndexedMatch #-}

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Prelude.Dec
open import Prelude.List
open import Prelude.Logic
open import Prelude.Vec

module Syntax.Sugar {𝑐 𝑑 𝑜 𝑠 𝑣}
                    (Constructor : Set 𝑐)
                    (DeviceId    : Set 𝑑)
                    (Operator    : Set 𝑜)
                    (Sensor      : Set 𝑠)
                    (Var         : Set 𝑣)
                    (fresh       : List Var → Var)
                    (fresh-∉     : ∀ xs → ¬ (fresh xs ∈ xs))
                    ⦃ _          : DecEq Var ⦄ where

open import Syntax.Base Constructor DeviceId Operator Sensor Var
open import Syntax.Closed Constructor DeviceId Operator Sensor Var

infix  9.4 _⇒_
_⇒_ : ∀ {n} → Vec Var n → Expr → Expr
xs ⇒ e = let y = fresh (FV e)
         in fun y ⦅ xs ⦆ e

infixr 9.3 def_⦅_⦆_⨾_
def_⦅_⦆_⨾_ : ∀ {n} → Var → Vec Var n → Expr → Expr → Expr
def x ⦅ xs ⦆ e ⨾ e' = val x ≐ (fun x ⦅ xs ⦆ e) ⨾ e'

infix  9.2 if_then_else_
if_then_else_ : Expr → Expr → Expr → Expr
if e then e⊤ else e⊥ = let thunk⊤  = [] ⇒ e⊤
                           thunk⊥ = [] ⇒ e⊥
                           chosen  = l (b mux) ∙ (e ∷ thunk⊤ ∷ thunk⊥ ∷ [])
                       in chosen ∙ []

⇒-closed : ∀ {Γ n} {xs : Vec Var n} {e} →
              Γ ⊢ (xs ⇒ e) closed →
              (toList xs ++ Γ) ⊢ e closed
⇒-closed {xs = xs} {e} p = FV→closed λ {z} z∈FVe → case z ∈? toList xs of λ where
                             (yes z∈xs) → ∈-++ˡ z∈xs
                             (no  z∉xs) → ∈-++ʳ (closed→FV p (∈-∖⁺ {ys = fresh (FV e) ∷ toList xs}
                                                                   z∈FVe
                                                                   (λ where
                                                                      here      → fresh-∉ (FV e) z∈FVe
                                                                      (there m) → z∉xs m)))

⇒-closed⁺ : ∀ {Γ n} {xs : Vec Var n} {e} →
              (toList xs ++ Γ) ⊢ e closed →
              Γ ⊢ (xs ⇒ e) closed
⇒-closed⁺ p = c-fun (weakening-closed there p)

def-closed : ∀ {Γ n} {x : Var} {xs : Vec Var n} {e e'} →
               Γ ⊢ (def x ⦅ xs ⦆ e ⨾ e') closed →
               ((x ∷ toList xs ++ Γ) ⊢ e closed) × ((x ∷ Γ) ⊢ e' closed)
def-closed (c-val (c-fun pe) pe') = pe , pe'

def-closed⁺ : ∀ {Γ n} {x : Var} {xs : Vec Var n} {e e'} →
                (x ∷ toList xs ++ Γ) ⊢ e closed →
                (x ∷ Γ) ⊢ e' closed →
                (Γ ⊢ (def x ⦅ xs ⦆ e ⨾ e') closed)
def-closed⁺ pe pe' = c-val (c-fun pe) pe'

if-closed : ∀ {Γ e e⊤ e⊥} →
              Γ ⊢ (if e then e⊤ else e⊥) closed →
              (Γ ⊢ e closed) × ((Γ ⊢ e⊤ closed) × (Γ ⊢ e⊥ closed))
if-closed (c-app (c-app _ (pe ∷ p⊤ ∷ p⊥ ∷ [])) []) = pe , (⇒-closed p⊤ , ⇒-closed p⊥)

if-closed⁺ : ∀ {Γ e e⊤ e⊥} →
               Γ ⊢ e closed →
               Γ ⊢ e⊤ closed →
               Γ ⊢ e⊥ closed →
               Γ ⊢ (if e then e⊤ else e⊥) closed
if-closed⁺ pe pe⊤ pe⊥ = c-app (c-app c-literal (pe ∷ ⇒-closed⁺ pe⊤ ∷ ⇒-closed⁺ pe⊥ ∷ [])) []
