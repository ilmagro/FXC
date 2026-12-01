{-# OPTIONS --cubical-compatible --safe #-}
{-# OPTIONS -WnoUnsupportedIndexedMatch #-}

open import Agda.Primitive
open import Prelude.Dec
open import Prelude.Equality
open import Prelude.List
open import Prelude.Logic
open import Prelude.Nat
open import Prelude.Vec

module Syntax.Closed {𝑐 𝑑 𝑜 𝑠 𝑣}
                     (Constructor : Set 𝑐)
                     (DeviceId    : Set 𝑑)
                     (Operator    : Set 𝑜)
                     (Sensor      : Set 𝑠)
                     (Var         : Set 𝑣)
                     ⦃ _          : DecEq Var ⦄ where

open import Syntax.Base Constructor DeviceId Operator Sensor Var

mutual
  FV : Expr → List Var
  FV (` x)            = x ∷ []
  FV (fun x₀ ⦅ xs ⦆ e) = FV e ∖ (x₀ ∷ toList xs)
  FV (e₀ ∙ es)        = FV e₀ ++ FV-vec es -- follow paper naming convention or agda naming convention ?
  FV (val x ≐ e ⨾ e') = FV e ++ (FV e' ∖ [ x ]) -- ditto
  FV (l _)            = []
  FV (w _)            = []

  FV-vec : ∀ {n} → Vec Expr n → List Var
  FV-vec []       = []
  FV-vec (x ∷ xs) = FV x ++ FV-vec xs

-- another approach based on a inductive predicate instead than on a function;
-- might be useful later
data _⊢_closed (Γ : List Var) : Expr → Set (𝑐 ⊔ 𝑑 ⊔ 𝑜 ⊔ 𝑠 ⊔ 𝑣) where
  c-var     : ∀ {x} → x ∈ Γ → Γ ⊢ ` x closed
  c-fun     : ∀ {n} {x₀ : Var} {xs : Vec Var n} {e} →
                (x₀ ∷ toList xs ++ Γ) ⊢ e closed →
                Γ ⊢ fun x₀ ⦅ xs ⦆ e closed
  c-app     : ∀ {n} {e₀} {es : Vec Expr n} →
                Γ ⊢ e₀ closed →
                All (Γ ⊢_closed) (toList es) →
                Γ ⊢ (e₀ ∙ es) closed
  c-val     : ∀ {x e e'} →
                Γ ⊢ e closed →
                (x ∷ Γ) ⊢ e' closed →
                Γ ⊢ (val x ≐ e ⨾ e') closed
  c-literal : ∀ {lit} → Γ ⊢ l lit closed
  c-nvalue  : ∀ {nv} → Γ ⊢ w nv closed

mutual
  weakening-closed : ∀ {Γ Δ e} →
                       Γ ⊆ Δ →
                       Γ ⊢ e closed →
                       Δ ⊢ e closed
  weakening-closed Γ⊆Δ (c-var x∈Γ)  = c-var (Γ⊆Δ x∈Γ)
  weakening-closed Γ⊆Δ (c-fun p)    = c-fun (weakening-closed (λ q → ⊎-elim ∈-++ˡ (λ r → ∈-++ʳ (Γ⊆Δ r)) (∈-++ q)) p)
  weakening-closed Γ⊆Δ (c-app p ps) = c-app (weakening-closed Γ⊆Δ p) (weakening-closed-all Γ⊆Δ ps)
  weakening-closed Γ⊆Δ (c-val p q)  = c-val (weakening-closed Γ⊆Δ p)
                                            (weakening-closed (λ where
                                                                 here        → here
                                                                 (there x∈Γ) → there (Γ⊆Δ x∈Γ))
                                                               q)
  weakening-closed _   c-literal    = c-literal
  weakening-closed _   c-nvalue     = c-nvalue

  weakening-closed-all : ∀ {Γ Δ es} →
                           Γ ⊆ Δ →
                           All (Γ ⊢_closed) es →
                           All (Δ ⊢_closed) es
  weakening-closed-all _   []       = []
  weakening-closed-all Γ⊆Δ (p ∷ ps) = weakening-closed Γ⊆Δ p ∷ weakening-closed-all Γ⊆Δ ps

mutual

  closed→FV : ∀ {Γ e} → Γ ⊢ e closed → FV e ⊆ Γ
  closed→FV (c-var p)   here = p
  closed→FV (c-fun p)   q    = let (x∈FVe , r) = ∈-∖ q
                               in ⊎-elim (λ t → ⊥-elim (r t))
                                         (λ t → t)
                                         (∈-++ (closed→FV p x∈FVe))
  closed→FV (c-app p ps) q   = ⊎-elim (closed→FV p) (closed→FV-vec ps) (∈-++ q)
  closed→FV (c-val p s) q    = ⊎-elim (closed→FV p)
                                      (λ r → let (x∈FVe' , x≢x') = ∈-remove r
                                             in case closed→FV s x∈FVe' of λ where
                                                  here      → ⊥-elim (x≢x' refl)
                                                  (there t) → t)

                                      (∈-++ q)
  closed→FV c-literal   ()
  closed→FV c-nvalue    ()

  closed→FV-vec : ∀ {Γ n} {es : Vec Expr n} → All (Γ ⊢_closed) (toList es) → FV-vec es ⊆ Γ
  closed→FV-vec {es = []}     []       ()
  closed→FV-vec {es = e ∷ es} (p ∷ ps) q  = ⊎-elim (closed→FV p) (closed→FV-vec ps) (∈-++ q)

mutual

  FV→closed : ∀ {Γ e} → FV e ⊆ Γ → Γ ⊢ e closed
  FV→closed {e = ` x}            p = c-var (p here)
  FV→closed {e = fun x₀ ⦅ xs ⦆ e} p = c-fun (FV→closed λ {y} y∈FVe → case y ∈? (x₀ ∷ toList xs) of λ where
                                                                      (yes q) → ∈-++ˡ q
                                                                      (no q)  → ∈-++ʳ (p (∈-∖⁺ y∈FVe q)))
  FV→closed {e = e₀ ∙ es}        p = c-app (FV→closed λ x'∈FVe₀ → p (∈-++ˡ x'∈FVe₀))
                                           (FV-vec→closed λ q → p (∈-++ʳ q))
  FV→closed {e = val x ≐ e ⨾ e'}  p = c-val (FV→closed λ q → p (∈-++ˡ q))
                                            (FV→closed λ {x'} q → case x' ≟ x of λ where
                                                                    (yes refl) → here
                                                                    (no x'≡x)  → there (p (∈-++ʳ (∈-remove⁺ q x'≡x))))
  FV→closed {e = l _}            p  = c-literal
  FV→closed {e = w _}            p  = c-nvalue

  FV-vec→closed : ∀ {Γ n} {es : Vec Expr n} → FV-vec es ⊆ Γ → All (Γ ⊢_closed) (toList es)
  FV-vec→closed {es = []}     p = []
  FV-vec→closed {es = e ∷ es} p = FV→closed (λ q → p (∈-++ˡ q)) ∷ FV-vec→closed λ q → p (∈-++ʳ q)

closed⟷FV-empty : ∀ e → ([] ⊢ e closed) ⟷ (FV e ≡ [])
closed⟷FV-empty e = (λ p → ⊆[]→≡[] (closed→FV p)) , λ { FVe≡[] → FV→closed λ x∈FVe → subst (_ ∈_) FVe≡[] x∈FVe }
