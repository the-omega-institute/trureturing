using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics;

internal sealed class GroverFourEigenvalueTransferDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/GroverFourEigenvalueTransfer.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/HilbertOperators/kubotasekidoyatayoshino2026grovertransfer");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact four-eigenvalue spectrum excludes perfect Grover transfer between distinct vertex-type states.",
        H("The four-eigenvalue obstruction to Grover transfer"),
        Blocks(
            Describe.Lean(DescribeId.Create("grover-four-eigenvalue-state"),
                DeclarationHandle.Create(Prefix + "vertexTypeState"),
                H("Vertex-type states on arcs"),
                StatementSource.FromAuthor(Disp(Equal(Call("vertexTypeState", F.Id("G"), F.Id("x")),
                    Call("mulVec", Call("conjTranspose", F.Id("d")), Call("basisVector", F.Id("x")))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Each arc is a dart with an origin and a terminus. The vertex-by-arc matrix d has entry inverse square root of the terminus degree at its terminus and zero elsewhere. The vertex-type state is the corresponding column of the adjoint. On positive-degree regular graphs d times its adjoint is the identity, since each vertex has k incoming darts and different terminal fibers are disjoint."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("grover-four-eigenvalue-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("Question 6.4"),
                StatementSource.FromAuthor(Disp(ClaimFormula())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Kubota, Sekido, Yata and Yoshino ask whether a connected k-regular graph with eigenvalues {k, ±k/2, 0} admits perfect state transfer. The graph is finite and simple. The spectrum is the exact set of distinct adjacency eigenvalues. The two vertices are distinct, the time is a positive integer, and the complex transfer phase has norm one. The transfer equation uses the original Grover matrix acting on darts."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("grover-four-eigenvalue-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("No transfer in the four-eigenvalue class"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For the Grover matrix U and arc reversal R, the entry formula gives U = R(2d*d − I). The identities dd* = I and dRd* = A/k imply that dU^t d* is the first-kind Chebyshev polynomial of A/k. The constant eigenspace forces phase one. Its projector is J/n by connectedness. The four spectral projectors have constant diagonal and each is nonzero, so transfer forces each Chebyshev value to have absolute value one.")),
                    Paragraph(Text(
                        "The scalar periods for the four eigenvalues are 1, 6, 4, and 3. The common unit-magnitude residues are 0 and 6 modulo 12. The zero residue returns the vertex to itself. At residue 6 the compressed matrix is I − 2E_0, where E_0 projects onto the zero eigenspace. Transfer to a distinct vertex forces E_0[x,x] = 1/2. The projector formula gives n(8 − k) = 6k.")),
                    Paragraph(Text(
                        "The cubic spectral identity counts twice the number q of edges in the graph induced by the neighbors of x, so 8nq = 3k^3. The two equations give 16q = k^2(8 − k). For 0 < k < 8 only k = 4 satisfies this divisibility condition, and then n = 6. The projector for the eigenvalue k/2 has zero diagonal at that pair. Orthogonality forces it to vanish, contradicting the exact spectrum."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("kubota-sekido-yata-yoshino-2026-grover-four-eigenvalue-transfer"),
                    ResolutionKind.Refuted))),
        []));

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula Field(string name) => Seq(Mathbb, Grp(F.Id(name)));

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Exists(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);

    private static Formula ClaimFormula()
    {
        Formula v = F.Id("V"), g = F.Id("G"), k = F.Id("k");
        Formula x = F.Id("x"), y = F.Id("y"), t = F.Id("t"), phase = F.Id("gamma");
        Formula half = new Formula.Fraction(k, D(2));
        Formula spectrum = Equal(Call("spectrum", Field("R"), Call("adjMatrix", g, Field("C"))),
            Seq(OpenBrace, k, Comma, half, Comma, D(0), Comma, Minus, half, CloseBrace));
        Formula transfer = Equal(
            Call("mulVec", Seq(Open, Call("grover", g), Close, Caret, Grp(t)),
                Call("vertexTypeState", g, x)),
            Call("smul", phase, Call("vertexTypeState", g, y)));
        Formula conditions = And(new Formula.Relation(x, FormulaRelationOperator.NotEqual, y),
            And(Seq(D(0), Lt, t), And(Equal(Call("norm", phase), D(1)), transfer)));
        Formula states = Exists("x", v, Exists("y", v, Exists("t", Field("N"),
            Exists("gamma", Field("C"), conditions))));
        Formula graph = Exists("G", Call("SimpleGraph", v), Seq(
            OpenBracket, Call("DecidableRel", Call("Adj", g)), CloseBracket, Sp,
            Exists("k", Field("N"), And(Call("Connected", g),
                And(Call("IsRegularOfDegree", g, k), And(spectrum, states))))));
        Formula body = Exists("V", F.Id("Type"), Seq(
            OpenBracket, Call("Fintype", v), CloseBracket, Sp,
            OpenBracket, Call("DecidableEq", v), CloseBracket, Sp, graph));
        return new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff, Seq(Open, body, Close));
    }
}
