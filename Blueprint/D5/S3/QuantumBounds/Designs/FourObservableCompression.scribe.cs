using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs;

internal sealed class FourObservableCompressionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/Designs/FourObservableCompression.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two leading rotation speeds determine the determinant range on real four-planes.",
        H("Sharp Four-Dimensional Skew Compression"),
        Blocks(
            Describe.Lean(
            DescribeId.Create("sharp-four-dimensional-skew-compression-range"),
            DeclarationHandle.Create(Owner + "sharp_compression_range"),
            H("The exact attained range"),
            StatementSource.FromAuthor(RangeFormula()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("The leading orthogonal planes have nonnegative speeds a and b "
                    + "with b at most a. The full operator has norm at most a, and its restriction "
                    + "to the orthogonal complement of the chosen first plane has norm at most b.")),
                Paragraph(Text("The compressed speeds are at most a and b respectively. "
                    + "For the second bound, use a unit vector in the four-plane orthogonal "
                    + "to both basis vectors of the first ambient plane.")),
                Paragraph(Text("Below dimension four there is no orthonormal four-frame. "
                    + "In dimension four every frame spans the ambient space, giving the "
                    + "single value a squared times b squared. In larger dimension, rotate "
                    + "one vector of the second plane toward an orthogonal unit vector. "
                    + "Multiplying that vector's original component by t multiplies the "
                    + "determinant by t squared. The endpoint and every intermediate value "
                    + "are attained, including when the interval is the singleton zero."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("four-dimensional-skew-compression-positive-maximum"),
                DeclarationHandle.Create(Owner + "compression_maximum_iff"),
                H("Equality at a positive maximum"),
                StatementSource.FromAuthor(EqualityFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a positive maximum the compressed speeds equal the "
                    + "two leading speeds. On each of the four block vectors the projected "
                    + "and ambient norms agree, so its image under the skew operator stays "
                    + "in the four-plane. Conversely, an orthogonal frame carrying the two "
                    + "ambient blocks gives the maximal determinant."))),
                DescribeRole.Theorem))));

    private static Formula Endpoint() => Seq(F.Id("a"), Caret, Grp(D(2)),
        F.Id("b"), Caret, Grp(D(2)));

    private static Formula RangeFormula() => Disp(new Formula.Aligned([
        Seq(Call("range", F.Id("Q"), Call("det", Call("compression", F.Id("T"), F.Id("Q"))))),
        Seq(Eq, Sp, Call("empty"), Sp, Call("if", Seq(Call("dim", F.Id("E")), Lt, D(4)))),
        Seq(Eq, Sp, Call("singleton", Endpoint()), Sp,
            Call("if", Seq(Call("dim", F.Id("E")), Eq, D(4)))),
        Seq(Eq, Sp, Call("Icc", D(0), Endpoint()), Sp,
            Call("if", Seq(Call("dim", F.Id("E")), Gt, D(4)))),
    ]));

    private static Formula EqualityFormula() => Disp(new Formula.Aligned([
        Seq(Call("det", Call("compression", F.Id("T"), F.Id("Q"))), Eq, Endpoint()),
        Seq(Leftrightarrow, Sp, Exists, Sp, F.Id("U"), Comma, Sp,
            Call("transpose", F.Id("U")), F.Id("U"), Eq, D(1), Sp, Land),
        Seq(Forall, Sp, F.Id("x"), Comma, Sp,
            Call("T", Call("Q", Call("U", F.Id("x")))), Eq,
            Call("Q", Call("U", Call("skewCanonical", F.Id("a"), F.Id("b"), F.Id("x"))))),
    ]));
}
