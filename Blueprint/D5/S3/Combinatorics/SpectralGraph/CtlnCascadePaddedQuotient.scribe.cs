using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CtlnCascadePaddedQuotientDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/SpectralGraph/CtlnCascadePaddedQuotient.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/liu2026unbounded");

    public DocumentDefinition Create()
    {
        var k = F.Id("k");
        var padding = F.Id("K");
        var paddingThreshold = Apply(Sub(padding, D(0)), k);
        var cascadeGuard = Seq(k, Sp, Geq, Sp, D(3));
        var radius = F.Id("r");
        var e = Varepsilon;
        var q = F.Id("q");
        var x = F.Id("x");
        var t = F.Id("t");
        var z = F.Id("z");
        var w = F.Id("w");
        var p = F.Id("p");
        var identity = F.Id("I");
        var ones = Seq(Mathbf, Grp(D(1)));
        var hubRow = Transpose(Sub(F.Id("e"), D(0)));
        var coreNonedge = F.Id("N");
        var nonedge = Sub(coreNonedge, Plus);
        var weightedCore = Multiply(coreNonedge, Sub(F.Id("D"), w));
        var weightedNonedge = Multiply(nonedge, Sub(F.Id("D"), p));
        var effective = F.Id("T");
        var quotient = F.Id("Q");
        var perturbation = Sub(F.Id("B"), e);
        var oneMinus = Subtract(D(1), e);
        var leading = Multiply(ones, Transpose(p));
        var fixedDelta = new Formula.Fraction(Multiply(Subtract(k, D(1)), e), oneMinus);
        var fixedQuotient = Apply(quotient, e, fixedDelta);
        var coefficient = Apply(F.Id("c"), e);
        var metric = Sub(F.Id("G"), padding);
        var compression = Sub(F.Id("C"), padding);
        var shiftedCore = Subtract(Multiply(t, identity), effective);
        var scalar = Apply(F.Id("s"), t);
        var correction = Add(D(1), new Formula.Fraction(scalar, padding));
        var topScale = Sub(F.Id("U"), Subtract(k, D(1)));
        var threshold = Multiply(Multiply(D(1, 0), Pow(D(3, 2), k)),
            Pow(Multiply(Multiply(D(1, 6), Pow(k, D(2))), topScale), D(1, 4)));
        var smallInterval = Seq(D(0), Sp, Lt, Sp, e, Sp, Lt, Sp, radius);
        var intervalClaim = Seq(Exists, Sp, radius, Comma, Sp, D(0), Sp, Lt, Sp, radius, Sp, Leq, Sp, D(1),
            Sp, Land, Sp, Forall, Sp, e, Comma, Sp, smallInterval, Sp, Longrightarrow, Sp);
        var b = Sub(F.Id("b"), e);

        return DocumentDefinition.Create(ScribeNode.Create(
            "Positive stability and strictly positive solutions for the padded CTLN cascade quotient.",
            H("The padded CTLN cascade quotient"),
            Blocks(
                Paragraph(Text("Put the clone first and the cascade core second. Write N for the core non-edge matrix, w for the column of core weights, and "), Math(p),
                    Text(" for the padded weight column with clone weight K and core weights w. The hub is vertex 0 and its weight is one.")),
                Describe.Lean(DescribeId.Create("ctln-padded-nonedge"),
                    DeclarationHandle.Create(Owner + "paddedNonedge"), H("Zero-column clone"),
                    StatementSource.FromAuthor(Disp(Equal(nonedge,
                        Apply(F.Id("blocks"), D(0), hubRow, D(0), coreNonedge)))),
                    AssessedProvenance.FromLiterature(Source),
                    Blocks(Paragraph(Text("The four block arguments are in row order. The clone column vanishes. The only missing input to the clone is from the hub, so the clone row on core columns is "), Math(hubRow),
                        Text(". This is Liu's construction in Lemma 2.3, with the clone placed first."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("ctln-padded-quotient"),
                    DeclarationHandle.Create(Owner + "paddedQuotient"), H("Padded matrix"),
                    StatementSource.FromAuthor(Disp(Equal(Apply(quotient, e, DeltaLower),
                        Add(Add(Multiply(e, identity), Multiply(oneMinus, leading)),
                            Multiply(Add(DeltaLower, e), weightedNonedge))))),
                    AssessedProvenance.FromLiterature(Source),
                    Blocks(Paragraph(Text("The matrix has complex entries, with real parameters and weights embedded into the complex numbers. The clone column of "),
                        Math(weightedNonedge), Text(" is zero, the clone row on the core remains "),
                        Math(hubRow), Text(", and the core block is "), Math(weightedCore), Text("."))),
                    DescribeRole.Definition),
                Describe.Lean(DescribeId.Create("ctln-padded-quotient-identification"),
                    DeclarationHandle.Create(Owner + "paddedQuotient_eq_quotientMatrix"), H("Identification with the clique quotient"),
                    StatementSource.FromAuthor(Disp(Equal(Apply(quotient, e, DeltaLower),
                        Apply(Seq(Operatorname, Grp(F.Id("quotientMatrix"))), p, nonedge, e, DeltaLower)))),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(Paragraph(Text("For natural k and K and arbitrary real epsilon and delta, use the natural class-size vector p in the clique quotient. The weighted column formulas agree after casting. Positive class sizes are required for the blow-up stability and positivity equivalences."))),
                    DescribeRole.Theorem),
                Paragraph(Text("For natural "), Math(cascadeGuard), Text(", fix "),
                    Math(Seq(Equal(q, Subtract(k, D(1))), Comma, Sp, Equal(DeltaLower, fixedDelta))),
                    Text(". For epsilon in the open unit interval this is the legal CTLN curve at exact ratio q. Along it, the matrix decomposes as")),
                new DocumentBlock.DisplayFormula(new Formula.Aligned([
                    Equal(fixedQuotient, Add(Multiply(oneMinus, leading), Multiply(e, perturbation))),
                    Equal(perturbation, Add(identity, Multiply(coefficient, weightedNonedge))),
                    Seq(Equal(coefficient, Add(D(1), new Formula.Fraction(q, oneMinus))), Comma, Quad, Sp,
                        Equal(Apply(F.Id("c"), D(0)), k))
                ])),
                Paragraph(Text("For the real clone weight K, define the padding threshold by "),
                    Math(Equal(paddingThreshold, threshold)), Text(". Here "), Math(topScale),
                    Text(" is the top cascade weight at scale ratio 1024.")),
                Describe.Lean(DescribeId.Create("ctln-padded-quotient-stability"),
                    DeclarationHandle.Create(Owner + "positiveStable_paddedQuotient"), H("Positive stability for sufficiently large padding"),
                    StatementSource.FromAuthor(Disp(Seq(
                        cascadeGuard, Sp, Land, Sp, padding, Sp, Geq, Sp, paddingThreshold, Sp, Longrightarrow, Sp,
                        intervalClaim,
                        Apply(Seq(Operatorname, Grp(F.Id("PositiveStable"))), fixedQuotient)))),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text("Positive stability means that the determinant of the shifted quotient is nonzero at every complex z with nonpositive real part.")),
                        Paragraph(Text("The padding bound makes K positive. Use the weighted mean and the core entries minus that mean as coordinates. A mean m and core difference vector u reconstruct the clone entry as "),
                            Math(Subtract(F.Id("m"), new Formula.Fraction(Multiply(Transpose(w), F.Id("u")), padding))),
                            Text(" and the core as "), Math(Add(Multiply(F.Id("m"), ones), F.Id("u"))),
                            Text(". The leading term acts by the total weight on the mean coordinate and by zero on the difference coordinates. The lower-right block of the limiting perturbation in these coordinates is")),
                        new DocumentBlock.DisplayFormula(new Formula.Aligned([
                            Equal(compression, Add(identity, Multiply(k, Multiply(Inverse(metric), effective)))),
                            Seq(Equal(metric, Add(identity, new Formula.Fraction(Multiply(ones, Transpose(w)), padding))),
                                Comma, Quad, Sp, Equal(effective, Subtract(weightedCore, Multiply(ones, hubRow))))
                        ])),
                        Paragraph(Text("Set "), Math(Equal(t, new Formula.Fraction(Subtract(z, D(1)), k))),
                            Text(". The padding metric is invertible because K is positive and the core weights are nonnegative. Multiplying the shifted compression by the metric on the left gives")),
                        new DocumentBlock.DisplayFormula(Equal(
                            Multiply(metric, Subtract(Multiply(z, identity), compression)),
                            Multiply(k, Add(shiftedCore,
                                Multiply(new Formula.Fraction(t, padding), Multiply(ones, Transpose(w))))))),
                        Paragraph(Text("If "), Math(Seq(Re, Sp, z, Sp, Leq, Sp, D(0))),
                            Text(", then "), Math(Seq(Re, Sp, t, Sp, Leq, Sp, new Formula.Negate(new Formula.Fraction(D(1), k)))),
                            Text(". On this domain the cascade resolvent estimate gives an invertible core shift and "),
                            Math(Seq(new Formula.Norm(scalar), Sp, Lt, Sp, padding)), Text(", where "),
                            Math(Equal(scalar, Multiply(t, Multiply(Transpose(w), Multiply(Inverse(shiftedCore), ones))))),
                            Text(". The bound keeps the rank-one determinant factor "), Math(correction),
                            Text(" nonzero. Positive stability of the compression and the positive total weight yield the small positive interval for the quotient."))),
                    DescribeRole.Theorem),
                Describe.Lean(DescribeId.Create("ctln-padded-quotient-positive-solution"),
                    DeclarationHandle.Create(Owner + "exists_positive_paddedQuotient_solution"), H("Positive solutions for nonnegative padding"),
                    StatementSource.FromAuthor(Disp(Seq(
                        cascadeGuard, Sp, Land, Sp, padding, Sp, Geq, Sp, D(0), Sp, Longrightarrow, Sp,
                        intervalClaim, Exists, Sp, x, Sp, Gt, Sp, D(0),
                        Comma, Sp, Equal(Multiply(fixedQuotient, x), ones)))),
                    AssessedProvenance.FromRepo(Source),
                    Blocks(
                        Paragraph(Text("The vector x is real and strictly positive in every coordinate. The matrix acts on its complex embedding.")),
                        Paragraph(Text("At epsilon zero, the perturbation has diagonal blocks 1 and "),
                            Math(Add(identity, Multiply(k, weightedCore))),
                            Text(". Its lower-left block vanishes and its upper-right block is "), Math(Multiply(k, hubRow)),
                            Text(". The core block has integer entries and its determinant is one modulo k, hence nonzero. The positive core solution extends to the clone with entry "),
                            Math(Subtract(D(1), Multiply(k, Sub(F.Id("v"), D(0))))),
                            Text(", which equals the core vertex-2 entry by that vertex's row equation.")),
                        Paragraph(Text("Continuity of the inverse preserves positivity of "),
                            Math(Equal(b, Multiply(Inverse(perturbation), ones))),
                            Text(" near zero. The quotient solution is "),
                            Math(Equal(x, new Formula.Fraction(b,
                                Add(e, Multiply(oneMinus, Multiply(Transpose(p), b)))))),
                            Text(". The denominator is positive on the stated interval because epsilon is positive and all weights are nonnegative."))),
                    DescribeRole.Theorem))));
    }

    private static Formula Sub(Formula value, Formula index) => new Formula.Subscript(value, index);
    private static Formula Pow(Formula value, Formula exponent) => new Formula.Power(value, exponent);
    private static Formula Transpose(Formula value) => Pow(value, F.Id("T"));
    private static Formula Inverse(Formula value) => Pow(value, new Formula.Negate(D(1)));

    private static Formula Apply(Formula function, params Formula[] arguments) =>
        new Formula.Apply(function, [.. arguments]);
}
