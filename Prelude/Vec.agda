{-# OPTIONS --cubical-compatible --safe #-}

open import Prelude.Nat

module Prelude.Vec where

infixr 5 _∷_
data Vec {𝑎} (A : Set 𝑎) : ℕ → Set 𝑎 where
  []  : Vec A zero
  _∷_ : ∀ {n} → A → Vec A n → Vec A (suc n)

-- Vec → List conversion

open import Prelude.List.Base

toList : ∀ {a} {A : Set a} {n : ℕ} → Vec A n → List A
toList []       = []
toList (x ∷ xs) = x ∷ toList xs
