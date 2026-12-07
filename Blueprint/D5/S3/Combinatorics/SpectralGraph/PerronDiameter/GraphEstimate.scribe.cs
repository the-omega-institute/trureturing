using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph.PerronDiameter;

internal sealed class GraphEstimateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/PerronDiameter/GraphEstimate.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/dudarov2023image");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One positive diameter correction tends to zero and bounds the square-root-normalized coordinate sum.",
        H("Diameter improvement for distance eigenvectors"),
        Blocks(
            Paragraph(Text(
                "Section 2.3 of Dudarov et al. uses division by √n in Theorems 10 and 11. "
                + "The unnumbered problem immediately afterward displays division by n. "
                + "Here S denotes the coordinate sum and n denotes the number of vertices.")),
            Entry("distance-eigenvector-squared-sum", "distance_eigenvector_sq_sum_lower_bound",
                "Squared coordinate sum at positive diameter",
                SquaredBound(),
                "Native shortest-path edge counts in a finite connected simple graph give a symmetric "
                + "kernel with zero diagonal, the triangle inequality and off-diagonal entries in [1, d], "
                + "where d is the graph diameter. Positive diameter gives at least two vertices. "
                + "Applying the distance-kernel theorem to the pointwise eigenvector equation for "
                + "a nonnegative unit vector gives 2dS² ≥ (d + 1)n + d − 1.",
                DescribeRole.Theorem),
            Entry("distance-diameter-correction", "diameterImprovement",
                "Diameter correction",
                null,
                "For natural d ≥ 1 the correction is f(d) = √(1 + 1/d) − 1. "
                + "At diameter zero it is f(0) = √2 − 1.",
                DescribeRole.Definition),
            Entry("distance-eigenvector-normalized-sum", "distance_eigenvector_positive_vanishing_correction",
                "Square-root-normalized bound with a positive vanishing correction",
                CorrectionBound(),
                "The square-root radicand exceeds one for every positive diameter, and √2 − 1 > 0 "
                + "at diameter zero. The reciprocal tends to zero at infinity, so continuity of the "
                + "square root gives f(d) → 0. For every finite connected simple graph and every "
                + "nonnegative unit distance eigenvector, including the Perron vector, the same f "
                + "gives the normalized bound. At positive diameter drop d − 1 from the squared "
                + "estimate, divide by 2dn and take nonnegative square roots. "
                + "At diameter zero the graph is a singleton, with S = 1 and equality. "
                + "Dudarov et al.'s Theorem 11 gives the stronger bound 4/(3√2) at diameter two.",
                DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string name, string title, Formula? formula, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            formula is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);

    private static Formula Improvement(Formula diameter) =>
        new Formula.Apply(F.Id("f"), [diameter]);

    private static Formula OperatorLimit() => Seq(Operatorname, Grp(F.Id("lim")));

    private static Formula Root(Formula radicand) => Seq(Sqrt, Grp(radicand));

    private static Formula CorrectionBound()
    {
        Formula d = F.Id("d"), k = F.Id("k");
        Formula lower = new Formula.Fraction(Seq(D(1), Sp, Plus, Sp, Improvement(d)), Root(D(2)));
        Formula normalized = new Formula.Fraction(F.Id("S"), Root(F.Id("n")));
        return Seq(Open, Forall, Sp, k, Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
            D(0), Sp, Lt, Sp, Improvement(k), Close, Sp, Land, Sp,
            Open, new Formula.Subscript(OperatorLimit(), Seq(k, To, Infty)), Sp,
            Improvement(k), Sp, Eq, Sp, D(0), Close, Sp, Land, Sp,
            lower, Sp, Leq, Sp, normalized, Sp, Land, Sp,
            Open, d, Sp, Eq, Sp, D(0), Sp, Implies, Sp, lower, Sp, Eq, Sp, normalized, Close);
    }

    private static Formula SquaredBound()
    {
        Formula d = F.Id("d"), n = F.Id("n"), s = F.Id("S");
        return Seq(D(2), Sp, d, Sp, new Formula.Power(s, D(2)), Sp, Geq, Sp,
            Open, d, Sp, Plus, Sp, D(1), Close, n, Sp, Plus, Sp, d, Sp, Minus, Sp, D(1));
    }
}
