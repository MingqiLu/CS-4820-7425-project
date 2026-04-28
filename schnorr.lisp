#|

 CS 4820 Formal Methods Project

 Formalizing Schnorr over an Abstract Cyclic Group in ACL2s

 This development replaces the earlier exponent-representation model
 with a more abstract interface.  The scalar field uses the Kestrel
 prime-fields library, and the group layer is introduced via
 encapsulated operations in the style of Kestrel crypto interfaces.

 The file is organized as follows:

 1. scalar field infrastructure from Kestrel prime fields
 2. an abstract cyclic-group interface
 3. Schnorr protocol definitions over the abstract group
 4. protocol well-formedness and completeness
 5. a simulator and HVZK-style acceptance theorem

|#

(in-package "ACL2S")
(set-gag-mode nil)

(modeling-admit-all)

(ld "/Users/lumingqi/acl2-work/acl2/books/rtl/rel11/package.lsp")
(ld "/Users/lumingqi/acl2-work/acl2/books/projects/numbers/package.lsp")
(ld "/Users/lumingqi/acl2-work/acl2/books/kestrel/prime-fields/package.lsp")

(include-book "kestrel/prime-fields/prime-fields" :dir :system)
(include-book "kestrel/prime-fields/prime-fields-rules" :dir :system)

#|

 Scalar Domain

 We use a fixed abstract group order q.  Scalars live in Z_q and are
 recognized with PFIELD::fep.  This follows the Kestrel style of
 reusing prime-field infrastructure instead of rebuilding modular
 arithmetic from scratch.

|#

(encapsulate
 (((group-order) => *))

 (local
  (defun group-order ()
    11))

 (defthm posp-of-group-order
   (posp (group-order)))

 (defthm group-order-is-11
   (equal (group-order) 11))

 (defthm group-order->1
   (< 1 (group-order))))

(in-theory (disable group-order-is-11))

(definec scalarp (x :all) :bool
  (PFIELD::fep x (group-order)))

(property scalarp-of-0 ()
  (scalarp 0))

(property scalarp-of-1 ()
  (scalarp 1))

(property scalarp-forward-to-natp (x :all)
  (implies (scalarp x)
           (natp x)))

(property scalar-add-closed (x y :all)
  (implies (and (scalarp x)
                (scalarp y))
           (scalarp (PFIELD::add x y (group-order)))))

(property scalar-sub-closed (x y :all)
  (implies (and (scalarp x)
                (scalarp y))
           (scalarp (PFIELD::sub x y (group-order)))))

(property scalar-mul-closed (x y :all)
  (implies (and (scalarp x)
                (scalarp y))
           (scalarp (PFIELD::mul x y (group-order)))))

#|

 Abstract Cyclic Group Interface

 The group is introduced through constrained operations, following the
 interface style used by Kestrel's elliptic-curve books.  The local
 witness uses field elements modulo the group order, but the exported
 development reasons only through the abstract interface and the laws
 below.

|#

(encapsulate

 (((group-elt-p *) => *)
  ((group-id) => *)
  ((group-gen) => *)
  ((group-op * *) => *
   :formals (u v)
   :guard (and (group-elt-p u)
               (group-elt-p v)))
  ((group-inv *) => *
   :formals (u)
   :guard (group-elt-p u))
  ((group-exp * *) => *
   :formals (u n)
   :guard (and (group-elt-p u)
               (scalarp n))))

 (local
  (defun group-elt-p (x)
    (scalarp x)))

 (local
  (defun group-id ()
    0))

 (local
  (defun group-gen ()
    1))

 (local
  (defun group-op (u v)
    (PFIELD::add u v (group-order))))

 (local
  (defun group-inv (u)
    (PFIELD::neg u (group-order))))

 (local
  (defun group-exp (u n)
    (PFIELD::mul u n (group-order))))

 (defthm group-elt-p-of-group-id
   (group-elt-p (group-id)))

 (defthm group-elt-p-of-group-gen
   (group-elt-p (group-gen)))

 (defthm group-elt-p-of-group-op
   (implies (and (group-elt-p u)
                 (group-elt-p v))
            (group-elt-p (group-op u v))))

 (defthm group-elt-p-of-group-inv
   (implies (group-elt-p u)
            (group-elt-p (group-inv u))))

 (defthm group-elt-p-of-group-exp
   (implies (and (group-elt-p u)
                 (scalarp n))
            (group-elt-p (group-exp u n))))

 (defthm group-op-associative
   (implies (and (group-elt-p u)
                 (group-elt-p v)
                 (group-elt-p w))
            (equal (group-op (group-op u v) w)
                   (group-op u (group-op v w)))))

 (defthm group-op-commutative
   (implies (and (group-elt-p u)
                 (group-elt-p v))
            (equal (group-op u v)
                   (group-op v u))))

 (defthm group-op-identity-left
   (implies (group-elt-p u)
            (equal (group-op (group-id) u)
                   u)))

 (defthm group-op-identity-right
   (implies (group-elt-p u)
            (equal (group-op u (group-id))
                   u)))

 (defthm group-op-inverse-left
   (implies (group-elt-p u)
            (equal (group-op (group-inv u) u)
                   (group-id)))
   :hints (("Goal"
            :in-theory (enable PFIELD::neg PFIELD::add))))

 (defthm group-op-inverse-right
   (implies (group-elt-p u)
            (equal (group-op u (group-inv u))
                   (group-id)))
   :hints (("Goal"
            :in-theory (enable PFIELD::neg PFIELD::add))))

 (defthm group-exp-of-0
   (implies (group-elt-p u)
            (equal (group-exp u 0)
                   (group-id))))

 (defthm group-cancel-inverse-on-left
   (implies (and (group-elt-p a)
                 (group-elt-p b))
            (equal (group-op a
                             (group-op (group-inv a) b))
                   b))
   :hints (("Goal"
            :use ((:instance group-op-associative
                             (u a)
                             (v (group-inv a))
                             (w b))
                  (:instance group-op-inverse-left
                             (u a))
                  (:instance group-op-identity-left
                             (u b)))
            :in-theory (disable group-op-associative
                                group-op-inverse-left
                                group-op-identity-left))))

 (defthm group-cancel-inverse-on-right
   (implies (and (group-elt-p a)
                 (group-elt-p b))
            (equal (group-op a
                             (group-op b (group-inv a)))
                   b))
   :hints (("Goal"
            :use ((:instance group-op-commutative
                             (u b)
                             (v (group-inv a)))
                  (:instance group-cancel-inverse-on-left
                             (a a)
                             (b b)))
            :in-theory (disable group-op-commutative
                                group-cancel-inverse-on-left))))

 (defthm group-exp-of-1
   (implies (group-elt-p u)
            (equal (group-exp u 1)
                   u)))

 (defthm group-exp-of-add
   (implies (and (group-elt-p u)
                 (scalarp x)
                 (scalarp y))
            (equal (group-exp u (PFIELD::add x y (group-order)))
                   (group-op (group-exp u x)
                             (group-exp u y))))
   :hints (("Goal"
            :use ((:instance PFIELD::mul-of-add-arg2
                             (x u)
                             (y1 x)
                             (y2 y)
                             (p (group-order))))
            :in-theory (enable group-exp
                               group-op
                               group-elt-p
                               scalarp))))

 (defthm group-exp-of-exp
   (implies (and (group-elt-p u)
                 (scalarp x)
                 (scalarp y))
            (equal (group-exp (group-exp u x) y)
                   (group-exp u (PFIELD::mul x y (group-order)))))
   :hints (("Goal"
            :use ((:instance PFIELD::mul-associative
                             (x u)
                             (y x)
                             (z y)
                             (p (group-order))))
            :in-theory (enable group-exp
                               group-elt-p
                               scalarp))))

 (defthm group-inv-of-group-exp
   (implies (and (group-elt-p u)
                 (scalarp x))
            (equal (group-inv (group-exp u x))
                   (group-exp u (PFIELD::neg x (group-order)))))
   :hints (("Goal"
            :in-theory (enable group-inv
                               group-exp
                               group-elt-p
                               scalarp
                               PFIELD::mul-of-neg-arg2))))

 (defthm group-inv-of-group-op
   (implies (and (group-elt-p u)
                 (group-elt-p v))
            (equal (group-inv (group-op u v))
                   (group-op (group-inv u)
                             (group-inv v))))
   :hints (("Goal"
            :in-theory (enable group-inv
                               group-op
                               group-elt-p
                               PFIELD::neg-of-add))))

 (defthm group-exp-of-sub
   (implies (and (group-elt-p u)
                 (scalarp x)
                 (scalarp y))
            (equal (group-exp u (PFIELD::sub x y (group-order)))
                   (group-op (group-exp u x)
                             (group-inv (group-exp u y)))))
   :hints (("Goal"
            :in-theory (enable PFIELD::sub)
            :use ((:instance group-exp-of-add
                             (u u)
                             (x x)
                             (y (PFIELD::neg y (group-order))))
                  (:instance group-inv-of-group-exp
                             (u u)
                             (x y)))
            :do-not-induct t)))

 (defthm generator-power-injective
   (implies (and (scalarp x)
                 (scalarp y))
            (equal (equal (group-exp (group-gen) x)
                          (group-exp (group-gen) y))
                   (equal x y)))))

#|

 Schnorr Protocol Definitions

 The statement is y = g^x.  A commitment is a = g^r.  The response is
 z = r + c*x in the scalar field.  Verification checks g^z = a * y^c
 in the abstract group.

|#

(defdata transcript
  (record (a . all)
          (c . all)
          (resp . all)))

(defun schnorr-statement (x)
  (group-exp (group-gen) x))

(defun schnorr-commit (r)
  (group-exp (group-gen) r))

(defun schnorr-response (r c x)
  (PFIELD::add r
               (PFIELD::mul c x (group-order))
               (group-order)))

(defun schnorr-verify (y a c z)
  (equal (group-exp (group-gen) z)
         (group-op a (group-exp y c))))

(defun valid-witnessp (x y)
  (and (scalarp x)
       (group-elt-p y)
       (equal y (schnorr-statement x))))

(defun transcript-wfp (tr)
  (and (group-elt-p (transcript-a tr))
       (scalarp (transcript-c tr))
       (scalarp (transcript-resp tr))))

(defun accepting-transcriptp (tr y)
  (and (transcript-wfp tr)
       (group-elt-p y)
       (schnorr-verify y
                       (transcript-a tr)
                       (transcript-c tr)
                       (transcript-resp tr))))

#|

 Protocol Well-Formedness

 These lemmas connect the abstract group layer and the scalar field to
 the concrete protocol definitions.

|#

(defthm schnorr-statement-closed
  (implies (scalarp x)
           (group-elt-p (schnorr-statement x))))

(defthm schnorr-commit-closed
  (implies (scalarp r)
           (group-elt-p (schnorr-commit r))))

(defthm schnorr-response-closed
  (implies (and (scalarp r)
                (scalarp c)
                (scalarp x))
           (scalarp (schnorr-response r c x))))

(defthm honest-transcript-wfp
  (implies (and (scalarp x)
                (scalarp r)
                (scalarp c))
           (transcript-wfp
            (transcript (schnorr-commit r)
                        c
                        (schnorr-response r c x)))))

#|

 Completeness

 An honestly generated Schnorr transcript verifies.

|#

(defthm schnorr-completeness
  (implies (and (scalarp x)
                (scalarp r)
                (scalarp c))
           (schnorr-verify (schnorr-statement x)
                           (schnorr-commit r)
                           c
                           (schnorr-response r c x)))
  :hints (("Goal"
           :use ((:instance group-exp-of-add
                            (u (group-gen))
                            (x r)
                            (y (PFIELD::mul c x (group-order))))
                 (:instance group-exp-of-exp
                            (u (group-gen))
                            (x x)
                            (y c))
                 (:instance PFIELD::mul-commutative
                            (x c)
                            (y x)
                            (p (group-order))))
           :in-theory (disable group-exp-of-add
                               group-exp-of-exp
                               PFIELD::mul-commutative))))

(defthm honest-transcript-is-accepting
  (implies (and (scalarp x)
                (scalarp r)
                (scalarp c))
           (accepting-transcriptp
            (transcript (schnorr-commit r)
                        c
                        (schnorr-response r c x))
            (schnorr-statement x))))

#|

 Simulator and HVZK-Style Acceptance

 The simulator chooses c and z in the scalar field and reconstructs
 a commitment a = g^z * (y^c)^(-1).  The theorem below shows that the
 simulated transcript is accepted by the verifier.

|#

(defun schnorr-sim-commit (y c z)
  (group-op (group-exp (group-gen) z)
            (group-inv (group-exp y c))))

(defun schnorr-sim-transcript (y c z)
  (transcript (schnorr-sim-commit y c z)
              c
              z))

(defthm schnorr-sim-commit-closed
  (implies (and (group-elt-p y)
                (scalarp c)
                (scalarp z))
           (group-elt-p (schnorr-sim-commit y c z))))

(defthm schnorr-sim-transcript-wfp
  (implies (and (group-elt-p y)
                (scalarp c)
                (scalarp z))
           (transcript-wfp (schnorr-sim-transcript y c z))))

(defthm schnorr-simulator-correct
  (implies (and (group-elt-p y)
                (scalarp c)
                (scalarp z))
           (accepting-transcriptp
            (schnorr-sim-transcript y c z)
            y))
  :hints (("Goal"
           :use ((:instance group-op-associative
                            (u (group-exp (group-gen) z))
                            (v (group-inv (group-exp y c)))
                            (w (group-exp y c)))
                 (:instance group-op-inverse-left
                            (u (group-exp y c)))
                 (:instance group-op-identity-right
                            (u (group-exp (group-gen) z))))
           :in-theory (disable group-op-associative
                               group-op-inverse-left
                               group-op-identity-right))))

(defthm honest-transcript-has-simulated-shape
  (implies (and (scalarp x)
                (scalarp r)
                (scalarp c))
           (equal (schnorr-commit r)
                  (schnorr-sim-commit (schnorr-statement x)
                                      c
                                      (schnorr-response r c x))))
  :hints (("Goal"
           :use ((:instance group-exp-of-add
                            (u (group-gen))
                            (x r)
                            (y (PFIELD::mul c x (group-order))))
                 (:instance group-exp-of-exp
                            (u (group-gen))
                            (x x)
                            (y c))
                 (:instance PFIELD::mul-commutative
                            (x c)
                            (y x)
                            (p (group-order)))
                 (:instance group-op-associative
                            (u (group-exp (group-gen) r))
                            (v (group-exp (group-gen)
                                          (PFIELD::mul c x (group-order))))
                            (w (group-inv
                                (group-exp (schnorr-statement x) c))))
                 (:instance group-op-inverse-right
                            (u (group-exp (schnorr-statement x) c)))
                 (:instance group-op-identity-right
                            (u (group-exp (group-gen) r))))
           :in-theory (disable group-exp-of-add
                               group-exp-of-exp
                               PFIELD::mul-commutative
                               group-op-associative
                               group-op-inverse-right
                               group-op-identity-right))))

#|

 Special Soundness

 We now connect accepting transcripts to an explicit extractor.  The
 main proof goes through a sequence of algebraic lemmas:

 1. every accepting transcript has simulator shape
 2. for Schnorr statements, simulator shape becomes a generator power
 3. two transcripts with the same commitment yield a scalar equation
 4. an inverse of the challenge difference yields the witness

|#

(defun inversep (x inv)
  (and (scalarp x)
       (scalarp inv)
       (equal (PFIELD::mul x inv (group-order))
              1)))

(defun schnorr-extract (z1 z2 c-diff-inv)
  (PFIELD::mul (PFIELD::sub z1 z2 (group-order))
               c-diff-inv
               (group-order)))

(defthm schnorr-extract-closed
  (implies (and (scalarp z1)
                (scalarp z2)
                (scalarp c-diff-inv))
           (scalarp (schnorr-extract z1 z2 c-diff-inv))))

(defthm accepting-transcript-has-simulated-shape
  (implies (accepting-transcriptp tr y)
           (equal (transcript-a tr)
                  (schnorr-sim-commit y
                                      (transcript-c tr)
                                      (transcript-resp tr))))
  :hints (("Goal"
           :use ((:instance group-op-associative
                            (u (transcript-a tr))
                            (v (group-exp y (transcript-c tr)))
                            (w (group-inv
                                (group-exp y (transcript-c tr)))))
                 (:instance group-op-inverse-right
                            (u (group-exp y (transcript-c tr))))
                 (:instance group-op-identity-right
                            (u (transcript-a tr))))
           :in-theory (disable group-op-associative
                               group-op-inverse-right
                               group-op-identity-right))))

(defthm schnorr-sim-commit-of-statement
  (implies (and (scalarp x)
                (scalarp c)
                (scalarp z))
           (equal (schnorr-sim-commit (schnorr-statement x) c z)
                  (group-exp (group-gen)
                             (PFIELD::sub z
                                          (PFIELD::mul x c (group-order))
                                          (group-order)))))
  :hints (("Goal"
           :use ((:instance group-exp-of-exp
                            (u (group-gen))
                            (x x)
                            (y c))
                 (:instance PFIELD::mul-commutative
                            (x c)
                            (y x)
                            (p (group-order)))
                 (:instance group-exp-of-sub
                            (u (group-gen))
                            (x z)
                            (y (PFIELD::mul x c (group-order)))))
           :in-theory (disable group-exp-of-exp
                               PFIELD::mul-commutative
                               group-exp-of-sub))))

#|
 Special Soundness

 We derive the standard extractor theorem over the abstract group by
 reusing the simulated-shape theorems already proved above.  Each
 accepting transcript determines the same reconstructed commitment, so
 two accepting transcripts with the same commitment force a scalar
 equation.  Kestrel's prime-field rules then finish the extraction.

|#

(defthm schnorr-verify-implies-sim-commit
  (implies (and (group-elt-p y)
                (group-elt-p a)
                (scalarp c)
                (scalarp z)
                (schnorr-verify y a c z))
           (equal a
                  (schnorr-sim-commit y c z)))
  :hints (("Goal"
           :use ((:instance group-op-associative
                            (u a)
                            (v (group-exp y c))
                            (w (group-inv (group-exp y c))))
                 (:instance group-op-inverse-right
                            (u (group-exp y c)))
                 (:instance group-op-identity-right
                            (u a))
                 (:instance group-op-associative
                            (u (group-exp (group-gen) z))
                            (v (group-inv (group-exp y c)))
                            (w (group-exp y c))))
           :in-theory (disable group-op-associative
                               group-op-inverse-right
                               group-op-identity-right)))
  :rule-classes nil)

(defthm schnorr-shape-equation
  (implies (and (valid-witnessp x y)
                (group-elt-p a)
                (scalarp c1)
                (scalarp c2)
                (scalarp z1)
                (scalarp z2)
                (schnorr-verify y a c1 z1)
                (schnorr-verify y a c2 z2))
           (equal (PFIELD::sub z1
                               (PFIELD::mul x c1 (group-order))
                               (group-order))
                  (PFIELD::sub z2
                               (PFIELD::mul x c2 (group-order))
                               (group-order))))
  :hints (("Goal"
           :use ((:instance schnorr-verify-implies-sim-commit
                            (y y)
                            (a a)
                            (c c1)
                            (z z1))
                 (:instance schnorr-verify-implies-sim-commit
                            (y y)
                            (a a)
                            (c c2)
                            (z z2))
                 (:instance schnorr-sim-commit-of-statement
                            (x x)
                            (c c1)
                            (z z1))
                 (:instance schnorr-sim-commit-of-statement
                            (x x)
                            (c c2)
                            (z z2))
                 (:instance generator-power-injective
                            (x (PFIELD::sub z1
                                            (PFIELD::mul x c1 (group-order))
                                            (group-order)))
                            (y (PFIELD::sub z2
                                            (PFIELD::mul x c2 (group-order))
                                            (group-order)))))
           :in-theory (disable schnorr-sim-commit-of-statement
                               generator-power-injective)))
  :rule-classes nil)

(defthm scalar-divisible-by-group-order
  (implies (scalarp x)
           (equal (integerp (* (/ (group-order)) x))
                  (equal x 0)))
  :hints (("Goal"
           :in-theory (enable group-order-is-11
                              scalarp))))

(defthm scalar-sub-equality-to-difference
  (implies (and (scalarp z1)
                (scalarp z2)
                (scalarp m1)
                (scalarp m2)
                (equal (PFIELD::sub z1 m1 (group-order))
                       (PFIELD::sub z2 m2 (group-order))))
           (equal (PFIELD::sub z1 z2 (group-order))
                  (PFIELD::sub m1 m2 (group-order))))
  :hints (("Goal"
           :in-theory (enable group-order-is-11
                              PFIELD::sub
                              PFIELD::add
                              PFIELD::neg)
           :use ((:instance scalar-divisible-by-group-order
                            (x z2))
                 (:instance scalar-divisible-by-group-order
                            (x m1))
                 (:instance scalar-divisible-by-group-order
                            (x m2)))))
  :rule-classes nil)

(defthm scalar-mul-preserves-sub-equality
  (implies (and (scalarp r)
                (scalarp a)
                (scalarp b)
                (scalarp c)
                (scalarp d)
                (equal (PFIELD::sub a b (group-order))
                       (PFIELD::sub c d (group-order))))
           (equal (PFIELD::sub (PFIELD::mul a r (group-order))
                               (PFIELD::mul b r (group-order))
                               (group-order))
                  (PFIELD::sub (PFIELD::mul c r (group-order))
                               (PFIELD::mul d r (group-order))
                               (group-order))))
  :hints (("Goal"
           :use ((:instance PFIELD::mul-of-sub-arg1
                            (x r)
                            (y1 a)
                            (y2 b)
                            (p (group-order)))
                 (:instance PFIELD::mul-of-sub-arg1
                            (x r)
                            (y1 c)
                            (y2 d)
                            (p (group-order))))
           :in-theory (disable PFIELD::mul-of-sub-arg1)))
  :rule-classes nil)

(defthm scalar-inverse-product-difference-is-x
  (implies (and (scalarp x)
                (scalarp c1)
                (scalarp c2)
                (scalarp c-diff-inv)
                (inversep (PFIELD::sub c1 c2 (group-order))
                          c-diff-inv))
           (equal (PFIELD::sub (PFIELD::mul (PFIELD::mul c1 c-diff-inv (group-order))
                                            x
                                            (group-order))
                               (PFIELD::mul (PFIELD::mul c2 c-diff-inv (group-order))
                                            x
                                            (group-order))
                               (group-order))
                  x))
  :hints (("Goal"
           :use ((:instance scalar-mul-preserves-sub-equality
                            (r x)
                            (a (PFIELD::mul c1 c-diff-inv (group-order)))
                            (b (PFIELD::mul c2 c-diff-inv (group-order)))
                            (c 1)
                            (d 0))
                  (:instance PFIELD::mul-of-1-arg2
                            (x x)
                            (p (group-order)))
                 (:instance PFIELD::mul-of-0-arg2
                            (x x)
                            (p (group-order))))
           :in-theory (enable inversep)))
  :rule-classes nil)

(defthm schnorr-difference-equation
  (implies (and (valid-witnessp x y)
                (group-elt-p a)
                (scalarp c1)
                (scalarp c2)
                (scalarp z1)
                (scalarp z2)
                (schnorr-verify y a c1 z1)
                (schnorr-verify y a c2 z2))
           (equal (PFIELD::sub z1 z2 (group-order))
                  (PFIELD::mul x
                               (PFIELD::sub c1 c2 (group-order))
                               (group-order))))
  :hints (("Goal"
           :use ((:instance schnorr-shape-equation)
                 (:instance scalar-sub-equality-to-difference
                            (z1 z1)
                            (z2 z2)
                            (m1 (PFIELD::mul x c1 (group-order)))
                            (m2 (PFIELD::mul x c2 (group-order))))
                 (:instance PFIELD::mul-of-sub-arg2
                            (x x)
                            (y1 c1)
                            (y2 c2)
                            (p (group-order))))
           :in-theory (disable PFIELD::mul-of-sub-arg2)))
  :rule-classes nil)

(defthm schnorr-extracts-witness
  (implies (and (valid-witnessp x y)
                (group-elt-p a)
                (scalarp c1)
                (scalarp c2)
                (scalarp z1)
                (scalarp z2)
                (scalarp c-diff-inv)
                (schnorr-verify y a c1 z1)
                (schnorr-verify y a c2 z2)
                (inversep (PFIELD::sub c1 c2 (group-order))
                          c-diff-inv))
           (equal (schnorr-extract z1 z2 c-diff-inv)
                  x))
  :hints (("Goal"
           :use ((:instance schnorr-difference-equation)
                 (:instance scalar-mul-preserves-sub-equality
                            (r c-diff-inv)
                            (a z1)
                            (b z2)
                            (c (PFIELD::mul c1 x (group-order)))
                            (d (PFIELD::mul c2 x (group-order))))
                 (:instance PFIELD::mul-commutative
                            (x z1)
                            (y c-diff-inv)
                            (p (group-order)))
                 (:instance PFIELD::mul-commutative
                            (x z2)
                            (y c-diff-inv)
                            (p (group-order)))
                 (:instance PFIELD::mul-commutative
                            (x c1)
                            (y x)
                            (p (group-order)))
                 (:instance PFIELD::mul-commutative
                            (x c2)
                            (y x)
                            (p (group-order)))
                 (:instance PFIELD::mul-commutative
                            (x c1)
                            (y c-diff-inv)
                            (p (group-order)))
                 (:instance PFIELD::mul-commutative
                            (x c2)
                            (y c-diff-inv)
                            (p (group-order)))
                 (:instance scalar-inverse-product-difference-is-x
                            (x x)
                            (c1 c1)
                            (c2 c2)
                            (c-diff-inv c-diff-inv)))
            :in-theory (enable schnorr-extract
                              inversep)
           :do-not-induct t
           :expand ((schnorr-extract z1 z2 c-diff-inv))
           :hands-off (PFIELD::sub)
           ))
  :rule-classes nil)

(defthm valid-witnessp-by-equality
  (implies (and (valid-witnessp x y)
                (scalarp x2)
                (equal x2 x))
           (valid-witnessp x2 y))
  :hints (("Goal"
           :in-theory (enable valid-witnessp
                              schnorr-statement))))

(defthm schnorr-special-soundness
  (implies (and (valid-witnessp x y)
                (group-elt-p a)
                (scalarp c1)
                (scalarp c2)
                (scalarp z1)
                (scalarp z2)
                (scalarp c-diff-inv)
                (not (equal c1 c2))
                (schnorr-verify y a c1 z1)
                (schnorr-verify y a c2 z2)
                (inversep (PFIELD::sub c1 c2 (group-order))
                          c-diff-inv))
           (valid-witnessp (schnorr-extract z1 z2 c-diff-inv)
                           y))
  :hints (("Goal"
           :use ((:instance valid-witnessp-by-equality
                            (x x)
                            (x2 (schnorr-extract z1 z2 c-diff-inv))
                            (y y))
                 (:instance schnorr-extract-closed
                            (z1 z1)
                            (z2 z2)
                            (c-diff-inv c-diff-inv))
                 (:instance schnorr-extracts-witness))
           :in-theory (disable schnorr-extract-closed
                               valid-witnessp-by-equality)))
  :rule-classes nil)

