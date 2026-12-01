{-# OPTIONS --cubical-compatible --safe #-}

open import Agda.Primitive
open import Prelude.Logic

module Prelude.List.Base where

open import Agda.Builtin.List public

[_] : ∀ {𝑎} {A : Set 𝑎} → A → List A
[ x ] = x ∷ []

infixr 5 _++_
_++_ : ∀ {𝑎} {A : Set 𝑎} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)
