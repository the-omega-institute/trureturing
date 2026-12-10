using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer;

internal sealed class SongSixDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/SongSix.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumRouting/song2026mixedtransfer");

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        string details) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(details))), DescribeRole.Theorem);

    private static Formula Transfer(Formula time, Formula power) => Seq(
        F.Id("U"), Open, time, Close, F.Id("e"), Underscore, F.Id("u"), Eq,
        GammaLower, Sp, F.Id("e"), Underscore, F.Id("v"), Sp, Iff, Sp,
        Exists, Sp, F.Id("n"), InMacro, Mathbb, Grp(F.Id("Z")), Comma, Sp,
        F.Id("t"), Eq, F.Id("n"), Tau, Sp, Land, Sp, F.Id("v"), Eq,
        F.Id("u"), F.Id("g"), Caret, Grp(power), Sp, Land, Sp, GammaLower, Eq, D(1));

    private static DocumentBlock Description(string id, string name, string title, DescribeRole role,
        string statement) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The frozen nonabelian Cayley graph gives phase-one transfers precisely on the sixths of its least period.",
        H("Exact period and transfer times for the six-point grid"),
        Blocks(
            Description("contract-period", "period", "Six-grid return period",
                DescribeRole.Definition, "Use the real number π/√3."),
            Paragraph(Text("Use the finite group G, unweighted connections C and order-six shift g from Witness. " +
                "The graph with arcs x → xs for s ∈ C is oriented and its underlying graph is connected. " +
                "Let A be its signed row-source adjacency, H = iA, U(t) = exp(−itH), and τ = π/(6√3). " +
                "The frozen result gives U(τ) as the row shift for g. The first ternary coordinate gives " +
                "a character with signed multiplicities (0,4,−4) and eigenvalue 4i√3 for A. " +
                "At transfer each character phase is a cube root, forcing integer multiples of τ.")),
            Theorem("forward-transfer", "forward_transfer_iff", "Exact transfers in Song’s convention",
                Transfer(F.Id("t"), Seq(Minus, F.Id("n"))),
                "The equivalence applies to every real t, source u and destination v in G, and complex phase γ. " +
                "Powers of the row shift act on columns by the inverse displacement."),
            Theorem("inverse-transfer", "inverse_transfer_iff", "Exact transfers for the opposite sign",
                Transfer(Seq(Minus, F.Id("t")), F.Id("n")),
                "The equivalence applies to every real t, all u,v in G and every complex γ. " +
                "The propagator is exp(itH) = U(−t)."),
            Theorem("least-period", "least_global_period", "Least positive global return",
                Seq(F.Id("T"), Eq, D(6), Tau, Eq, Frac, Grp(Pi), Grp(Sqrt, Grp(D(3)))),
                "T is the least real t > 0 with exp(tA) equal to the identity. " +
                "The order-six shift returns exactly at indices divisible by six."),
            Theorem("six-grid", "connected_oriented_cayley_six_grid", "Realization from every vertex",
                Seq(Lambda, Eq, Frac, Grp(D(1)), Grp(D(6)), Mathbb, Grp(F.Id("Z")),
                    Slash, Mathbb, Grp(F.Id("Z"))),
                "At every vertex u, the connected graph with oriented connections C has distinct supported " +
                "Hermitian eigenvalues zero and −4√3. Its least positive Song return at u is T = π/√3. " +
                "The displayed Λ equals the residues t/T of all times t that transfer from u to some vertex."))));
}
