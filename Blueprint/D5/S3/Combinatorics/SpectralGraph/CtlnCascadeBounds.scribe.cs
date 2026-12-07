using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CtlnCascadeBoundsDocument : IScribeDocumentDefinition
{
    private const string Domain = "D5/S3/Combinatorics/SpectralGraph/";
    private const string Owner = Domain + "CtlnCascadeBounds.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/liu2026unbounded");

    public DocumentDefinition Create()
    {
        var k = F.Id("k");
        var n = F.Id("n");
        var i = F.Id("i");
        var j = F.Id("j");
        var t = F.Id("t");
        var padding = F.Id("K");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var complex = Seq(Mathbb, Grp(F.Id("C")));
        var core = Sub(F.Id("I"), k);
        var nonedge = Sub(Sub(F.Id("N"), k), Seq(i, Comma, j));
        var weights = Sub(F.Id("w"), k);
        var weightSum = Sub(F.Id("S"), k);
        var radius = Sub(F.Id("L"), k);
        var minPadding = Sub(F.Id("K"), Seq(D(0), Comma, k));
        var sizeThreshold = Pow(D(2), Multiply(D(6, 4, 0), k));
        var shift = App(Sub(F.Id("B"), k), t);
        var ones = Seq(Mathbf, Grp(D(1)));
        var inverse = Pow(shift, new Formula.Negate(D(1)));
        var weightedScalar = Multiply(Multiply(t, Pow(weights, Seq(Mathrm, Grp(F.Id("T"))))),
            Multiply(inverse, ones));
        var atLeastThree = Seq(D(3), Sp, Leq, Sp, k);
        var halfPlane = Seq(Re, Sp, t, Sp, Leq, Sp, new Formula.Negate(new Formula.Fraction(D(1), k)));

        var entriesStatement = Seq(Bind(Forall, k, naturals),
            Bind(Forall, Seq(i, Comma, Sp, j), core), nonedge, Sp, InMacro, Sp,
            OpenBrace, D(0), Comma, Sp, D(1), CloseBrace);
        var uniformStatement = new Formula.Aligned([
            Seq(Bind(Forall, k, naturals), atLeastThree, Sp, Amp, Longrightarrow, Sp,
                Bind(Forall, padding, reals), minPadding, Sp, Leq, Sp, padding, Sp, Longrightarrow),
            Seq(Amp, Bind(Forall, t, complex), halfPlane, Sp, Longrightarrow, Sp,
                NotEqual(App(Op("det"), shift), D(0)), Sp, Land, Sp,
                new Formula.Norm(weightedScalar), Sp, Lt, Sp, padding)
        ]);
        var sizeStatement = new Formula.Aligned([
            Seq(Bind(Forall, Seq(k, Comma, Sp, n), naturals), atLeastThree, Sp, Land, Sp,
                sizeThreshold, Sp, Leq, Sp, n, Sp, Amp, Longrightarrow, Sp, Bind(Exists, padding, naturals)),
            Seq(Amp, Equal(padding, Subtract(n, weightSum)), Sp, Land, Sp,
                minPadding, Sp, Leq, Sp, padding, Sp, Land, Sp, Equal(Add(weightSum, padding), n))
        ]);

        return DocumentDefinition.Create(ScribeNode.Create(
            "Uniform CTLN cascade resolvent bounds and exact integer padding.",
            H("Uniform resolvent and exact padding size"),
            Blocks(
                Paragraph(Text("For Liu’s core, write "), Math(core), Text(" for the core index type, "),
                    Math(Sub(F.Id("N"), k)), Text(" for the non-edge matrix, "),
                    Math(weights), Text(" for the vector of natural-number class weights, and "),
                    Math(Equal(shift, Subtract(Multiply(t, F.Id("I")), Sub(F.Id("T"), k)))),
                    Text(" for the shift of the effective matrix. The dot product with the weight vector uses ordinary matrix transpose. "),
                    Ref(Source.Value)),
                Paragraph(Text("Let "),
                    Math(Equal(weightSum, Seq(Sub(Sum, Seq(i, Sp, InMacro, Sp, core)), Sp, Sub(weights, i)))),
                    Text(" be the total core weight. Set "),
                    Math(Equal(radius, Multiply(Multiply(D(1, 6), Pow(k, D(2))),
                        Sub(F.Id("U"), Subtract(k, D(1)))))),
                    Text(" and "), Math(Equal(minPadding, Multiply(Multiply(D(1, 0), Pow(D(3, 2), k)), Pow(radius, D(1, 4))))),
                    Text(". These are natural numbers, cast to the reals in the resolvent inequality.")),
                Describe.Lean(DescribeId.Create("ctln-cascade-nonedge-binary"),
                    DeclarationHandle.Create(Owner + "nonedge_zero_or_one"),
                    H("Binary entries of the non-edge matrix"),
                    StatementSource.FromAuthor(Disp(entriesStatement)),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(Paragraph(Text("Each row of the non-edge matrix is a single indicator or a sum of indicators at two distinct columns. This bounds the sum of the entry norms in each row of the effective matrix by the total weight plus one, using the single hub-column correction."))),
                    DescribeRole.Lemma),
                Describe.Lean(DescribeId.Create("ctln-cascade-uniform-resolvent"),
                    DeclarationHandle.Create(Owner + "cascade_uniform_resolvent"),
                    H("Uniform bound for the weighted resolvent scalar"),
                    StatementSource.FromAuthor(Disp(uniformStatement)),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text("The positive denominator bound and the characteristic polynomial identity give invertibility throughout the half-plane. Inverting the shift against the all-ones vector supplies the unit-forced solution. "),
                            Ref(Domain + "CtlnCascadeCoordinateBounds.cascadeP_denominator_bound"),
                            Text(" · "), Ref(Domain + "CtlnCascade.cascade_charpoly")),
                        Paragraph(Text("For "), Math(Seq(new Formula.Norm(t), Sp, Leq, Sp, radius)),
                            Text(", use the coordinate estimate. At larger radii, use "),
                            Math(Seq(Multiply(D(2), Seq(Open, Add(weightSum, D(1)), Close)), Sp, Leq, Sp, radius)),
                            Text(" in the row equation at a coordinate of maximal modulus to bound every scaled coordinate by two. Summing with the class weights bounds the scalar by "),
                            Math(Multiply(Multiply(D(9), Pow(D(3, 2), k)), Pow(radius, D(1, 4)))),
                            Text(", which is strictly below the minimum padding weight. Dividing the scalar by the padding weight gives a correction of modulus below one in the rank-one determinant formula for the padded compression. "),
                            Ref(Domain + "CtlnCascadeCoordinateBounds.cascade_resolvent_coordinate_bound"))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("ctln-cascade-exact-padding"),
                    DeclarationHandle.Create(Owner + "exact_padding_size"),
                    H("A sufficient size for an exact integer padding weight"),
                    StatementSource.FromAuthor(Disp(sizeStatement)),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text("The Chebyshev bound on the logarithm of the least common multiple from one through k − 1 bounds the top weight by "),
                            Math(Pow(D(2), Multiply(D(4, 0), k))), Text(". Consequently "),
                            Math(Seq(radius, Sp, Leq, Sp, Pow(D(2), Multiply(D(4, 4), k)))),
                            Text(" and "), Math(Seq(Add(weightSum, minPadding), Sp, Leq, Sp, sizeThreshold)),
                            Text(". For every size in the statement, natural-number subtraction now yields a clone weight meeting the minimum and attaining that size exactly.")),
                        Paragraph(Text("This supplies the size budget for the exact-size construction at ratio k − 1, which answers the logarithmic lower-bound question in Section 5 of Liu’s arXiv:2612.00072v2. "),
                            Ref(Domain + "CtlnCascadeExactSize.exists_logarithmic_witnesses"))),
                    DescribeRole.Theorem))));
    }

    private static Formula App(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Pow(Formula value, Formula exponent) => new Formula.Power(value, exponent);
    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));
    private static Formula Bind(Formula quantifier, Formula variable, Formula type) =>
        Seq(quantifier, Sp, variable, Colon, Sp, type, Comma, Sp);
}
