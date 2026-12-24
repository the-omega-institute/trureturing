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
            Paragraph(Text("Let E be a finite-dimensional real inner product space and F the "
                + "ordered index set with two left and two right indices. Frame(E) "
                + "consists of the linear isometries from the real Euclidean space on F to E. "
                + "Here T is real-linear and Mat(F,R) consists of real square matrices on F. "
                + "A matrix acts on column vectors on F. The operator K(a,b) has block matrix "
                + "with zero diagonal blocks, upper right block minus diag(a,b) and lower "
                + "left block diag(a,b).")),
            Paragraph(Text("A LeadingPlanes(T,a,b) certificate gives T adjoint equal to minus T, "
                + "0 ≤ b ≤ a, and a frame L with T(Lx)=L(K(a,b)x) for every x. It bounds the "
                + "norm of Tx by a times the norm of x for every x in E, and by b times the "
                + "norm of x when x is orthogonal to the first left and first right vectors "
                + "of L.")),
            Describe.Lean(
            DescribeId.Create("sharp-four-dimensional-skew-compression-range"),
            DeclarationHandle.Create(Owner + "sharp_compression_range"),
            H("The exact attained range"),
            StatementSource.FromAuthor(RangeFormula()),
            AssessedProvenance.FromRepo(),
            Blocks(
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

    private static Formula Id(string name) => F.Id(name);
    private static Formula Real => Seq(Mathbb, Grp(Id("R")));
    private static Formula Dim => Call("dim", Id("E"));
    private static Formula Frame => Call("Frame", Id("E"));
    private static Formula Leading => Call("LeadingPlanes", Id("T"), Id("a"), Id("b"));
    private static Formula Parameters() => Seq(Forall, Sp, Id("T"), Colon,
        Id("E"), To, Sp, Id("E"), Comma, Sp, Forall, Sp, Id("a"), Comma, Id("b"), InMacro, Sp, Real, Comma);

    private static Formula Endpoint() => Seq(Id("a"), Caret, Grp(D(2)), Id("b"), Caret, Grp(D(2)));

    private static Formula DetCompression() =>
        Call("det", Seq(Id("Q"), Caret, Grp(Star), Id("T"), Id("Q")));

    private static Formula RangeFormula() => Disp(new Formula.Aligned([
        Parameters(),
        Seq(Open, D(4), Le, Sp, Dim, Implies, Sp, Leading, Close, Implies),
        Seq(OpenBrace, DetCompression(), Mid, Sp, Id("Q"), InMacro, Sp, Frame, CloseBrace, Eq,
            Begin, Grp(Id("cases")),
            Emptyset, Amp, Dim, Lt, D(4), RowBreak,
            OpenBrace, Endpoint(), CloseBrace, Amp, Dim, Eq, D(4), RowBreak,
            Grp(), OpenBracket, D(0), Comma, Endpoint(), CloseBracket, Amp, Dim, Gt, D(4),
            End, Grp(Id("cases"))),
    ]));

    private static Formula EqualityFormula() => Disp(new Formula.Aligned([
        Parameters(),
        Seq(Forall, Sp, Id("L"), Colon, Leading, Comma, Sp, D(0), Lt, Id("b"), Implies, Sp,
            Forall, Sp, Id("Q"), InMacro, Sp, Frame, Comma),
        Seq(Open, DetCompression(), Eq, Endpoint()),
        Seq(Leftrightarrow, Sp, Exists, Sp, Id("U"), InMacro, Sp, Call("Mat", Id("F"), Real), Comma, Sp,
            Id("U"), Caret, Grp(Id("t")), Id("U"), Eq, D(1), Land),
        Seq(Open, Forall, Sp, Id("x"), InMacro, Sp, Real, Caret, Grp(Id("F")), Comma, Sp,
            Call("T", Call("Q", Seq(Id("U"), Id("x")))), Eq,
            Call("Q", Seq(Id("U"), Call("K", Id("a"), Id("b")), Id("x"))), Close, Close),
    ]));
}
