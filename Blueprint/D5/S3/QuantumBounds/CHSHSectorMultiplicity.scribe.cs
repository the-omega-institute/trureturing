using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds;

internal sealed class CHSHSectorMultiplicityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/CHSHSectorMultiplicity.";

    private static Formula A(byte j) => Seq(F.Id("A"), Underscore, Grp(D(j)));
    private static Formula B(byte j) => Seq(F.Id("B"), Underscore, Grp(D(j)));
    private static Formula Call(string name, params Formula[] args) => Seq(
        Operatorname, Grp(F.Id(name)), Open, Seq(args), Close);
    private static Formula E(string matrix, params Formula[] value) => Seq(
        F.Id("E"), Underscore, Grp(F.Id(matrix)), Open, Seq(value), Close);
    private static Formula M(params Formula[] value) => Call("m", value);
    private static Formula AreaDim(params Formula[] value) => Call("d", value);
    private static Formula Square(string variable) => Seq(F.Id(variable), Caret, Grp(D(2)));
    private static Formula Spec(string matrix) => Seq(
        Operatorname, Grp(F.Id("spec")), Underscore, Grp(Mathbb, Grp(F.Id("R"))),
        Open, F.Id(matrix), Close);

    private static DocumentBlock.Describe Statement(
        string name, string id, string title, Formula formula, string text,
        DescribeRole role = DescribeRole.Theorem) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The commutator eigenspaces determine the finite-dimensional CHSH multiplicities.",
        H("CHSH Sector Multiplicities"),
        Blocks(
            Paragraph(Text(
                "The index types m and n are finite and have decidable equality. "
                + "The matrices A0 and A1 act on complex columns indexed by m, and B0 and B1 "
                + "act on columns indexed by n. In the spectral statements the four matrices "
                + "are Hermitian and square to the identity, except that the commutator sign "
                + "equivalence assumes these conditions just for A0. The definitions and "
                + "the local trace formula use no Hermitian or involution hypotheses. "
                + "Write d(c) and m(s) for the complex dimensions of the C and S eigenspaces. "
                + "The real spectrum consists of real numbers whose complex scalar shift "
                + "of the matrix is singular. Empty index types are allowed.")),
            Statement("chsh", "the-four-term-chsh-matrix", "The four-term CHSH matrix",
                Seq(F.Id("S"), Eq,
                    Call("kron", A(0), Comma, B(0)), Plus, Call("kron", A(0), Comma, B(1)),
                    Plus, Call("kron", A(1), Comma, B(0)), Minus, Call("kron", A(1), Comma, B(1))),
                "Here kron is the Kronecker product.", DescribeRole.Definition),
            Statement("area", "the-commutator-term", "The commutator term",
                Seq(F.Id("C"), Eq, Minus, Call("kron",
                    Seq(A(0), A(1), Minus, A(1), A(0)), Comma,
                    Seq(B(0), B(1), Minus, B(1), B(0)))),
                "Landau's identity gives the CHSH square as four times the identity plus C.",
                DescribeRole.Definition),
            Statement("sector", "the-complex-matrix-eigenspace", "The complex matrix eigenspace",
                Seq(E("M", F.Id("x")), Eq, Ker, Sp, Open, F.Id("M"), Minus, F.Id("x"), F.Id("I"), Close),
                "For any finite complex square matrix M and complex x, the columns in this "
                + "submodule satisfy Mv = xv.", DescribeRole.Definition),
            Statement("chshSignEquiv", "opposite-chsh-eigenspaces", "Opposite CHSH eigenspaces",
                Seq(Square("s"), Neq, D(4), Rightarrow, Sp,
                    E("S", F.Id("s")), Sim, Sp, E("S", Minus, F.Id("s"))),
                "For complex s with s squared different from four, multiplication by the lifted "
                + "left commutator is a complex linear equivalence. Its inverse multiplies by "
                + "the lifted right commutator scaled by minus the inverse of s squared minus four.",
                DescribeRole.Definition),
            Statement("areaSignEquiv", "opposite-commutator-eigenspaces",
                "Opposite commutator eigenspaces",
                Seq(E("C", F.Id("c")), Sim, Sp, E("C", Minus, F.Id("c"))),
                "For every complex c, the first left observable tensored with the identity is "
                + "an involution that interchanges the two eigenspaces.", DescribeRole.Definition),
            Statement("lowerEndpoint", "the-lower-endpoint-is-the-chsh-kernel",
                "The lower endpoint is the CHSH kernel",
                Seq(E("C", Minus, D(4)), Eq, Ker, Sp, F.Id("S")),
                "The Hermitian square vanishes on precisely the kernel of S."),
            Statement("sectorDimension", "the-two-roots-fill-a-sector",
                "The two roots fill a sector",
                Seq(F.Id("r"), Neq, D(0), Rightarrow, Sp, AreaDim(Square("r"), Minus, D(4)), Eq,
                    M(F.Id("r")), Plus, M(Minus, F.Id("r"))),
                "For any nonzero complex r, the two projectors using S divided by r split "
                + "the sector into eigenspaces at r and minus r."),
            Statement("balancedSectorDimension", "nonzero-area-splits-evenly",
                "Nonzero area splits evenly",
                Seq(F.Id("r"), Neq, D(0), Land, Sp, Square("r"), Neq, D(4), Rightarrow, Sp,
                    AreaDim(Square("r"), Minus, D(4)), Eq, D(2), M(F.Id("r"))),
                "For such complex roots, the sign equivalence gives the same dimension for "
                + "the two summands."),
            Statement("areaSpectrumBounds", "commutator-spectrum-bounds",
                "The commutator spectrum lies between minus four and four",
                Seq(F.Id("c"), InMacro, Sp, Spec("C"), Rightarrow, Sp,
                    Minus, D(4), Leq, Sp, F.Id("c"), Leq, D(4)),
                "The square law gives the lower bound for a real spectral value c. "
                + "Apply it to minus c to obtain the upper bound."),
            Statement("rootsOfArea", "the-two-real-roots-occur",
                "The two real roots occur with equal multiplicity",
                Seq(F.Id("r"), Eq, Sqrt, Grp(D(4), Plus, F.Id("c")), Quad,
                    Pm, Sp, F.Id("r"), InMacro, Sp, Spec("S"), Quad,
                    M(F.Id("r")), Eq, M(Minus, F.Id("r")), Quad,
                    AreaDim(F.Id("c")), Eq, D(2), M(F.Id("r"))),
                "Assume c is in the real spectrum of C, is greater than minus four, and is "
                + "different from zero. The positive dimension of the commutator eigenspace "
                + "ensures that both CHSH roots occur."),
            Statement("zeroSectorTrace", "the-zero-sector-sign-excess",
                "The CHSH trace gives the zero-sector sign excess",
                Seq(Re, Sp, Call("tr", F.Id("S")), Eq, D(2), Open,
                    M(D(2)), Minus, M(Minus, D(2)), Close),
                "Count the Hermitian eigenvalues with their eigenspace dimensions. Opposite "
                + "eigenvalues distinct from plus and minus two cancel, and zero contributes "
                + "zero. The complementary sum of the two multiplicities is d(0)."),
            Statement("traceLocal", "the-trace-in-local-observables",
                "The trace uses only the four local traces",
                Seq(Call("tr", F.Id("S")), Eq,
                    Call("tr", A(0)), Open, Call("tr", B(0)), Plus, Call("tr", B(1)), Close,
                    Plus, Call("tr", A(1)), Open, Call("tr", B(0)), Minus, Call("tr", B(1)), Close),
                "The trace is linear and the trace of a Kronecker product is the product "
                + "of the traces."),
            Statement("twoPointMultiplicity", "two-point-area-multiplicities",
                "The two-point area hypothesis fixes every multiplicity",
                Seq(Spec("C"), Subseteq, OpenBrace, F.Id("N"), Comma, Minus, F.Id("N"), CloseBrace,
                    Quad, Sp, F.Id("s"), Eq, D(0), Rightarrow, Sp, D(2), M(F.Id("s")), Eq, F.Id("D"),
                    Quad, Sp, F.Id("s"), Neq, D(0), Rightarrow, Sp, D(4), M(F.Id("s")), Eq, F.Id("D")),
                "Assume N is real and positive and the real root s satisfies s squared equal "
                + "to four plus N or four minus N. D is the cardinality of the joint index "
                + "type. If D is positive these dimensions ensure occurrence. At N equal "
                + "to four, the zero root has multiplicity D divided by two."))));
}
