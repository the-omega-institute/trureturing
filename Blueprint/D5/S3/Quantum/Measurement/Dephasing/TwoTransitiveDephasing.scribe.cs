using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Dephasing;

internal sealed class TwoTransitiveDephasingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/Dephasing/TwoTransitiveDephasing.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Covariant dephasing has one real parameter per orbital and is uniform exactly for 2-transitive relabellings.",
        H("Relabelling symmetry and uniform dephasing"),
        Blocks(
            Paragraph(Text(
                "Let G be a group of permutations of N labels, and let U(g) be the permutation matrix that sends "
                + "the basis vector at x to the basis vector at g(x). The set D(G) consists of the completely positive "
                + "linear maps Φ on complex N by N matrices that fix every basis projector |x⟩⟨x| and satisfy "
                + "Φ(U(g) ρ U(g)*) = U(g) Φ(ρ) U(g)* for every g in G and every matrix ρ. Trace preservation "
                + "follows from these conditions. An orbital is an orbit of G on ordered pairs of distinct labels.")),
            Describe.Lean(
                DescribeId.Create("covariant-dephasing-uniform-iff"),
                DeclarationHandle.Create(Prefix + "covariantDephasing_eq_uniform_iff"),
                H("Uniform dephasing characterizes 2-transitivity"),
                StatementSource.FromAuthor(UniformStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "The matrix diag(ρ) keeps the diagonal of ρ and has zeros elsewhere. The group G is 2-transitive "
                        + "when some element of G carries any ordered pair of distinct labels to any other. "
                        + "Already the inclusion in the uniform family forces 2-transitivity.")),
                    Paragraph(Text(
                        "The statement has no lower bound on N. For N ≤ 1 there is no ordered pair of distinct labels, "
                        + "so every G is 2-transitive, D(G) consists of the identity map alone, and every c gives that "
                        + "map. The parameter interval is then [0,1] for N = 1, where the quotient by zero is read as "
                        + "zero, and the single point 1 for N = 0. The interval has its usual meaning for N ≥ 2.")),
                    Paragraph(Text(
                        "The Choi matrix of Φ is positive semidefinite. Fixing the basis projectors makes its diagonal "
                        + "entry at (a,b) vanish for a ≠ b, so the whole row and column vanish. Hence Φ multiplies each "
                        + "entry of ρ by the matching entry of a positive semidefinite matrix C with unit diagonal. "
                        + "Covariance says that C is constant on orbitals.")),
                    Paragraph(Text(
                        "Any real function f on orbitals gives a Hermitian zero-diagonal matrix H(f) whose entry at (x,y) "
                        + "has real plus imaginary part f(x,y), and every invariant Hermitian zero-diagonal matrix arises "
                        + "once in this way. If G is 2-transitive, f is a constant c. Testing 1 + H(f) on the all-ones "
                        + "vector and on a difference of two basis vectors gives the two bounds on c. Conversely, "
                        + "1 + H(f) is a nonnegative combination of the all-ones matrix J and (N·1 − J)*(N·1 − J). "
                        + "If G is not 2-transitive, take f to be the indicator of one orbital. For a small positive t "
                        + "the matrix 1 + tH(f) is positive semidefinite and lies outside the uniform family.")),
                    Paragraph(Text(
                        "The ingredients are known. Completely positive maps that preserve diagonal entries were "
                        + "characterized by Li and Woerdeman (Linear Algebra Appl. 255, 1997, 247–258); a unital channel "
                        + "that fixes the diagonal matrices is entrywise multiplication by a correlation matrix (stated "
                        + "with that reference as Proposition 24 of arXiv:2306.04077v1). The uniform family with the "
                        + "range −1/(N−1) ≤ c ≤ 1 is the phase-damping channel of King (arXiv:quant-ph/0204172v2, "
                        + "Definition 4). Matrices invariant under a permutation group form its centralizer algebra, "
                        + "spanned by the 0-1 matrices of the orbits on ordered pairs (Higman's coherent configurations, "
                        + "see arXiv:2208.04049v1, Section 2). The two statements here combine these facts. No source "
                        + "for the combined statements was found in the searches made, and no novelty is claimed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("covariant-dephasing-dimension"),
                DeclarationHandle.Create(Prefix + "finrank_vectorSpan_covariantDephasing"),
                H("One real parameter per orbital"),
                StatementSource.FromAuthor(DimensionStatement()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The real affine dimension of D(G) is the dimension of the real span of differences of its members. "
                    + "The real encoding identifies that span with a subspace of the real functions on orbitals. Every "
                    + "direction f occurs because 1 + tH(f) is positive semidefinite for a small positive t, so the "
                    + "subspace is the whole space. A pair of distinct orbitals exchanged by transposition contributes "
                    + "two parameters, the real and imaginary parts of one complex entry."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Quantum/Foundation/FiniteKrausRepresentation"))]));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Family() => new Formula.Apply(Seq(Mathcal, Grp(F.Id("D"))), [F.Id("G")]);

    private static Formula UniformStatement()
    {
        var c = F.Id("c");
        var n = F.Id("N");
        return Disp(new Formula.Aligned([
            Seq(Open, Family(), Sp, Subseteq, Sp, OpenBrace, Rho, Sp, Mapsto, Sp, c, Rho, Plus,
                Open, D(1), Minus, c, Close, Apply("diag", Rho), Sp, Mid, Sp,
                c, InMacro, Sp, Mathbb, Grp(F.Id("R")), CloseBrace, Sp,
                Iff, Sp, Apply("TwoTransitive", F.Id("G")), Close, Sp, Land),
            Seq(Open, Family(), Eq, OpenBrace, Rho, Sp, Mapsto, Sp, c, Rho, Plus, Open, D(1), Minus, c, Close,
                Apply("diag", Rho), Sp, Mid, Sp, c, InMacro, Sp, Mathbb, Grp(F.Id("R")), Comma, Sp,
                Minus, Frac, Grp(D(1)), Grp(Seq(n, Minus, D(1))), Sp, Le, Sp, c, Sp, Le, Sp, D(1), CloseBrace),
            Seq(Iff, Sp, Apply("TwoTransitive", F.Id("G")), Close),
        ]));
    }

    private static Formula DimensionStatement() =>
        Disp(Seq(Apply("affdim", Family()), Eq, Apply("card", Apply("Orbitals", F.Id("G")))));
}
