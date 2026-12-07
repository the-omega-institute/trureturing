using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.Weyl;

internal sealed class CubicWeylProjectionContactDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Algebra/Weyl/CubicWeylProjectionContact";
    private static Formula Par(Formula a) => Seq(Open,a,Close);
    private static Formula V(string name) => F.Id(name);
    private static Formula C(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula N(int n) => global::StrataLint.Scribe.DefinitionDsl.Num(n);
    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) =>
        new Formula.Logic(Par(a), op, Par(b));
    private static Formula And(params Formula[] xs) =>
        xs.Reverse().Aggregate((a,b) => Logic(b, FormulaLogicOperator.And, a));
    private static Formula Imp(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula IffEq(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Mul(params Formula[] xs) => xs.Aggregate((a,b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Multiply, b));
    private static Formula Scale(Formula c, Formula a) =>
        C("smul", c, a);
    private static Formula Add(Formula a, Formula b) =>
        new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Pow(Formula a, int n) => new Formula.Power(Par(a), N(n));
    private static Formula Fr(Formula a, Formula b) => new Formula.Fraction(a,b);
    private static Formula All(string names, Formula domain, Formula body)
    {
        foreach (var name in names.Split(' ').Reverse())
            body = new Formula.Bind(FormulaQuantifier.ForAll,
                FormulaIdentifier.Create(name), domain, body);
        return body;
    }
    private static Formula Complex => Seq(Mathbb, Grp(V("C")));
    private static Formula A => V("A");
    private static Formula X => V("X");
    private static Formula Y => V("Y");
    private static Formula Lam => V("lambda");
    private static Formula Nu => V("nu");
    private static Formula Zeta => V("zeta");
    private static Formula E => C("E", X, Lam);
    private static Formula Q => C("E", Y, Nu);
    private static Formula P => C("P", X, Y, Lam, Nu);
    private static Formula Star(Formula a) => C("star", a);
    private static Formula Cube(Formula a) => Eq(Pow(a,3), N(1));
    private static Formula Unitary(Formula a) => And(
        Eq(Mul(Star(a),a), N(1)), Eq(Mul(a,Star(a)), N(1)));
    private static Formula Projection(Formula a) => And(
        Eq(Mul(a,a), a), Eq(Star(a), a));
    private static Formula Range(Formula x, Formula lam, Formula e) => All("a", A,
        IffEq(Eq(Mul(e,V("a")), V("a")), Eq(Mul(x,V("a")), Scale(lam,V("a")))));
    private static Formula AlgebraScope(Formula body) => All("A", V("Type"), Imp(And(
        C("Ring",A), C("Algebra",Complex,A), C("StarRing",A),
        C("StarModule",Complex,A)), body));
    private static Formula SpectralStatement() => AlgebraScope(All("X",A,
        All("lambda",Complex,Imp(And(Cube(X),Unitary(X),Cube(Lam)),And(
            Projection(E), Eq(Mul(X,E),Scale(Lam,E)), Eq(Mul(E,X),Scale(Lam,E)),
            Range(X,Lam,E))))));
    private static Formula ContactStatement() => AlgebraScope(All("X Y",A,
        All("zeta lambda nu",Complex,Imp(And(
            Cube(X),Cube(Y),Unitary(X),Unitary(Y),C("IsPrimitiveRoot",Zeta,N(3)),
            Eq(Mul(X,Y),Scale(Zeta,Mul(Y,X))),Cube(Lam),Cube(Nu)),And(
                Projection(E),Projection(Q),Range(X,Lam,E),Range(Y,Nu,Q),
                Eq(Mul(E,Q,E),Scale(Fr(N(1),N(3)),E)),
                Eq(Mul(Q,E,Q),Scale(Fr(N(1),N(3)),Q)),
                Eq(Mul(Star(P),P),E),Eq(Mul(P,Star(P)),Q))))));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Character polynomials of cubic Weyl unitaries give exact spectral projections, " +
        "two-sided compression by one third, complete matrix units, and explicit right-ideal coordinates.",
        H("Cubic Weyl spectral projection contact"),
        Blocks(
            Paragraph(Text("Let A be any complex unital associative star algebra: Ring A, " +
                "Algebra C A, StarRing A and StarModule C A. No dimension, topology, " +
                "norm, faithfulness or nontriviality assumption is required. Scalar " +
                "multiplication below is the given complex algebra action. Define " +
                "E(X,lambda)=(1+lambda inverse times X+(lambda inverse times X) squared)/3, " +
                "and P(X,Y,lambda,nu)=sqrt(3) times E(Y,nu) E(X,lambda). " +
                "These are precisely spectralProjection and polarContact in the Lean source.")),
            new DocumentBlock.DisplayFormula(Disp(Eq(E, Fr(Add(Add(N(1),
                Scale(Fr(N(1),Lam),X)), Pow(Scale(Fr(N(1),Lam),X),2)), N(3))))),
            new DocumentBlock.DisplayFormula(Disp(Eq(P, Scale(Seq(Sqrt,Grp(N(3))),Mul(Q,E))))),
            Describe.Lean(
                DescribeId.Create("cubic-character-spectral-projection"),
                DeclarationHandle.Create(Owner + ".spectralProjection_spec"),
                H("The actual marked spectral projection"),
                StatementSource.FromAuthor(Disp(SpectralStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every complex mark whose cube is one is allowed, " +
                    "including the trivial mark. The polynomial is a self-adjoint idempotent, " +
                    "is a left and right eigenvector for multiplication by X with that mark, " +
                    "and its right ideal EA, the range of left multiplication by E, is exactly " +
                    "the corresponding eigenspace of left " +
                    "multiplication on A. Thus the construction has the spectral range " +
                    "property, including a zero eigenspace. For U=lambda inverse times X, " +
                    "U cubed is one. Its average (1+U+U squared)/3 is fixed by multiplication " +
                    "by U on both sides. Unitarity gives star U=U squared, proving " +
                    "self-adjointness; the fixed-average identity proves idempotence."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cubic-weyl-two-sided-contact"),
                DeclarationHandle.Create(Owner + ".contact"),
                H("Exact compression and normalized partial isometry"),
                StatementSource.FromAuthor(Disp(ContactStatement())),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Write E=E(X,lambda), F=E(Y,nu) and P=sqrt(3)FE. " +
                        "The statement includes both star projections and both exact spectral " +
                        "range characterizations, then EFE=E/3, FEF=F/3, star(P)P=E " +
                        "and P star(P)=F. The only mixed hypothesis is XY=zeta YX " +
                        "for a primitive third root zeta. Neither compression is assumed.")),
                    Paragraph(Text("Normalize U=lambda inverse times X and V=nu inverse " +
                        "times Y. The same Weyl relation holds. If B is the average of U, " +
                        "BU=UB=B, so B V B=zeta B V B. Since zeta differs from one, " +
                        "this compressed mode is zero. The relation U V squared=zeta " +
                        "squared times V squared U annihilates B V squared B as well, " +
                        "because the square of a primitive cubic root also differs from one. " +
                        "Expanding only the three-term character polynomial of V leaves B/3. " +
                        "The reversed Weyl relation uses zeta squared and gives the other " +
                        "compression. Self-adjointness and idempotence reduce the two " +
                        "normalized contact products to these compressions, with " +
                        "sqrt(3) squared=3.")),
                    Paragraph(Text("This is the classical Weyl--Heisenberg character-projection " +
                        "argument. No open-problem or originality claim is made. " +
                        "The theorem supplies the abstract operator step of the marked " +
                        "Moonshine comparison. It does not identify the original geometric " +
                        "half incidences, compute ground ranks, or assert that P itself " +
                        "is a positive element. On Hilbert-space operator realizations " +
                        "the two final identities describe the normalized contact partial " +
                        "isometry from the E range onto the F range."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cubic-weyl-character-resolution"),
                DeclarationHandle.Create(Owner + ".spectral_resolution"),
                H("Orthogonal cubic characters resolve the identity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every complex unital star algebra A, every unitary X " +
                    "with X cubed equal to one, and every primitive cubic root zeta, set " +
                    "E(i)=spectralProjection(X,zeta to the natural value of i), for i in Fin 3. " +
                    "For all distinct i,j, E(i)E(j)=0, and the sum of the three E(i) is one. " +
                    "Distinct eigenvalues annihilate mixed products. The actual character " +
                    "identity 1+zeta+zeta squared=0, together with zeta inverse=zeta squared, " +
                    "cancels the two nonconstant modes in the sum of the projections."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cubic-weyl-contact-frame"),
                DeclarationHandle.Create(Owner + ".contact_frame"),
                H("The complete contact frame"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every A,X,Y,zeta,nu satisfying the contact hypotheses " +
                    "above, with X cubed=Y cubed=nu cubed=1, both X,Y unitary, zeta a primitive " +
                    "cubic root and XY=zeta times YX, define F=spectralProjection(Y,nu) and " +
                    "V(i)=star(polarContact(X,Y,zeta to the natural value of i,nu)). " +
                    "Then V(i)=sqrt(3)E(i)F. For every i, star(V(i))V(i)=F, " +
                    "V(i)star(V(i))=E(i), E(i)V(i)=V(i), and V(i)F=V(i). " +
                    "For every i,j, star(V(i))V(j) is F if i=j and zero otherwise. " +
                    "The sum of V(i)star(V(i)) is one. The two diagonal products directly " +
                    "use contact. Orthogonality uses the actual E(i), and completeness " +
                    "uses spectral_resolution. These identities require no positive star order."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cubic-weyl-matrix-units"),
                DeclarationHandle.Create(Owner + ".matrix_unit_spec"),
                H("Actual complete star matrix units in A"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the same universally quantified Weyl hypotheses, " +
                    "matrixUnit(X,Y,zeta,nu,i,j) is M(i,j)=V(i)star(V(j)), an actual element " +
                    "of A. For every i,j,k,l in Fin 3, M(i,j)M(k,l)=M(i,l) if j=k and " +
                    "zero otherwise. For every i,j, star(M(i,j))=M(j,i). The sum of M(i,i) " +
                    "is one. This completeness identity is consumed by the inverse proof of " +
                    "weylLinearEquiv. Nontriviality is not assumed, so no nonzero-rank claim " +
                    "is implicit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cubic-weyl-operator-coordinates"),
                DeclarationHandle.Create(Owner + ".operator_coordinates"),
                H("Corner coefficients, reconstruction, and multiplication"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the same Weyl hypotheses, for every a in A define " +
                    "C(a,i,j)=star(V(i))aV(j), the function operatorCoordinates. For all " +
                    "a,i,j, F C(a,i,j)=C(a,i,j) and C(a,i,j)F=C(a,i,j), so the coefficients " +
                    "lie in the corner F A F. Every a is exactly the double sum over i,j " +
                    "of V(i)C(a,i,j)star(V(j)). For all a,b,i,j, C(ab,i,j) is the sum " +
                    "over k of C(a,i,k)C(b,k,j). Also C(star(a),i,j)=star(C(a,j,i)). " +
                    "Both reconstruction and multiplication insert the proved completeness " +
                    "sum, and preserve the order of every factor."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("cubic-weyl-right-ideal-equivalence"),
                DeclarationHandle.Create(Owner + ".weylLinearEquiv"),
                H("An explicit complex linear equivalence"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every A,X,Y,zeta,nu and proofs of the same Weyl " +
                    "hypotheses, weylLinearEquiv constructs a Mathlib LinearEquiv over C " +
                    "from A to Fin 3 -> fixedRightIdeal(F). The actual Submodule " +
                    "fixedRightIdeal(F) has carrier {a in A : F a=a}; because F is " +
                    "idempotent it is the right ideal F A and the range of left " +
                    "multiplication by F. The forward map sends a to the tuple whose " +
                    "ith entry is star(V(i))a. Membership follows by taking adjoints of " +
                    "V(i)F=V(i). The inverse sends x to the sum over i of V(i)x(i). " +
                    "For a, inverse-after-forward is the completeness sum multiplied " +
                    "on the right by a. For x, forward-after-inverse annihilates every " +
                    "off-diagonal summand, and the remaining F x(i) equals x(i). " +
                    "Both inverse proofs and the additive and scalar laws are Lean proof " +
                    "fields of this concrete equivalence; no finite dimension is assumed."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("cubic-weyl-constructive-decomposition"),
                DeclarationHandle.Create(Owner + ".weyl_decomposition"),
                H("Constructive decomposition and operator reconstruction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every complex unital star algebra A, every X,Y in A " +
                    "with X cubed=Y cubed=1 and X,Y unitary, every primitive cubic root zeta, " +
                    "and every complex nu with nu cubed=1, assume XY=zeta times YX. " +
                    "There exists a complex linear equivalence e from A to Fin 3 -> " +
                    "fixedRightIdeal(spectralProjection(Y,nu)). For all a,i its ith value, " +
                    "coerced to A, is star(V(i))a. For every tuple x its inverse value is " +
                    "the sum over i of V(i)x(i). Every a is the double sum over i,j of " +
                    "V(i)C(a,i,j)star(V(j)). For every a,b,i,j, C(ab,i,j) is the sum " +
                    "over k of C(a,i,k)C(b,k,j). Here V and C are the actual contact " +
                    "vectors and operator coefficients defined above. The witness is the " +
                    "explicit weylLinearEquiv, with both inverses proved from orthogonality " +
                    "and completeness. This is a classical algebraic construction for the " +
                    "four-arc comparison; geometric incidence and ground ranks remain " +
                    "outside its conclusion."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("commuting-cubic-joint-invariant-defect"),
                DeclarationHandle.Create(Owner + ".joint_invariant_defect_spec"),
                H("Joint invariants recovered from measured cubic defects"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let A be any complex unital star algebra, with Ring A, " +
                        "Algebra C A, StarRing A and StarModule C A. Let U,V be unitary " +
                        "elements with U cubed=V cubed=1 and UV=VU. Define " +
                        "E=spectralProjection(U,1), F=spectralProjection(V,1), P=EF, " +
                        "Q=(1-E)F+E(1-F), R=(1-E)(1-F), and the measured defect " +
                        "D=star(1-U)(1-U)+star(1-V)(1-V). The hypotheses allow order " +
                        "dividing three and zero sectors; exact order three is unnecessary.")),
                    Paragraph(Text("E and F commute. P,Q,R are star projections with " +
                        "PQ=PR=QR=0 and P+Q+R=1. The individual squared defects equal " +
                        "3(1-E) and 3(1-F). Consequently D=3Q+6R, D squared=9Q+36R, " +
                        "and P=1-D/2+D squared/18. Thus P is recovered from the measured " +
                        "sum without access to the individual charge labels. For every a in A, " +
                        "Pa=a if and only if Ua=a and Va=a, and Da=0 if and only if Pa=a. " +
                        "The proof uses spectralProjection_spec at the actual mark one, " +
                        "and derives star(U)=U squared from unitarity and the cubic relation.")),
                    Paragraph(Text("Both sharp gap remainders have explicit single-star-square " +
                        "certificates: D-3(1-P)=3R=star(sqrt(3)R)(sqrt(3)R), and " +
                        "6(1-P)-D=3Q=star(sqrt(3)Q)(sqrt(3)Q). All scalars use the given " +
                        "complex algebra action. These identities imply 3(1-P) <= D <= " +
                        "6(1-P) in any star representation whose order makes star squares " +
                        "nonnegative. The theorem itself assumes no order, norm or topology. " +
                        "It includes Da=0, Da=3a and Da=6a for every a fixed by P,Q,R, " +
                        "respectively. Hence a nonzero vector in the Q or R sector attains " +
                        "the corresponding endpoint; existence of such a vector is a separate " +
                        "condition, and sharpness in a particular representation is conditional " +
                        "on the relevant sector being nonzero.")),
                    Paragraph(Text("For the marked Leech-Monster comparison, use the actual " +
                        "charge returns U_g=star(L(lambda_g)) R_cut(lambda_g) on the closed " +
                        "neutral balance space. Cancellation of the left and opposite-right " +
                        "cocycles must supply a unitary representation of the two-generator " +
                        "group F_3 squared; its generators provide U,V here. This source " +
                        "identity is an application hypothesis, not a consequence of the " +
                        "algebraic theorem. If J denotes the prescribed Jones cap, a separate " +
                        "geometric covariance identity " +
                        "R_cut(lambda_g) J star(R_cut(lambda_g))=" +
                        "L(lambda_g) J star(L(lambda_g)) for every g is sufficient to keep " +
                        "the joint invariant average in the cap. The observable D detects " +
                        "joint invariance, but does not supply that covariance, the primitive " +
                        "mixed E/Q reflection identity, cutting compatibility, or physical " +
                        "outgoing conjugation. No resolution of that original geometric " +
                        "problem or literature novelty is claimed."))),
                DescribeRole.Theorem))));
}
