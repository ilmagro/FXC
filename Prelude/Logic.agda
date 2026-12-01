{-# OPTIONS --cubical-compatible --safe #-}

open import Agda.Primitive

module Prelude.Logic where

open import Agda.Builtin.Sigma public

_×_ : ∀ {𝑎 𝑏} → Set 𝑎 → Set 𝑏 → Set (𝑎 ⊔ 𝑏)
A × B = Σ A λ _ → B

infixl 3.4 _×_

data _⊎_ {𝑎 𝑏} (A : Set 𝑎) (B : Set 𝑏) : Set (𝑎 ⊔ 𝑏) where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

infixl 3.2 _⊎_

⊎-elim : ∀ {𝑎 𝑏 𝑐} {A : Set 𝑎} {B : Set 𝑏} {C : Set 𝑐} → (A → C) → (B → C) → A ⊎ B → C
⊎-elim p q (inl a) = p a
⊎-elim p q (inr b) = q b

data ⊥ : Set where

¬_ : ∀ {𝑎} → Set 𝑎 → Set 𝑎
¬ A = A → ⊥

infix 3.5 ¬_

⊥-elim : ∀ {𝑎} {A : Set 𝑎} → ⊥ → A
⊥-elim ()

_⟷_ : ∀ {𝑎 𝑏} → Set 𝑎 → Set 𝑏 → Set (𝑎 ⊔ 𝑏)
A ⟷ B = (A → B) × (B → A)

infix 3.1 _⟷_

case_of_ : ∀ {𝑎 𝑏} {A : Set 𝑎} {B : Set 𝑏} → A → (A → B) → B
case x of f = f x

infix 0 case_of_
