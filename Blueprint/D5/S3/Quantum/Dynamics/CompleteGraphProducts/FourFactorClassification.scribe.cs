using static StrataLint.Scribe.DefinitionDsl;
using StrataLint.Scribe;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics.CompleteGraphProducts;

internal sealed class FourFactorClassificationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Dynamics/CompleteGraphProducts/FourFactorClassification";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite four-factor certificate obligations imply both graph classifications.",
        H("Four complete graph products"),
        Blocks(
            Paragraph(Text("The normalized direct spectrum is invariant under permutation of shifted orders. A factor of order two makes the direct spectrum real with zero integral over one period and value one at time zero. It therefore has a zero at a positive time. The Cartesian amplitude factors into the single- and triple-product amplitudes. For all shifted orders at least two, the finite certificate hypotheses rule out direct zeros, and continuity and periodicity produce a positive return floor.")),
            Paragraph(Text("T is TripleFloorEvidence and C is FourCertificateEvidence. P(a,b,c,d) means all four shifted orders are at least one, and H(a,b,c,d) means all four are at least two. B and D are the Cartesian and direct products of the complete graphs with the indicated shifted orders, V is their common vertex set, and S is sedentariness at a vertex.")),
            Describe.Lean(
                DescribeId.Create("four-family-sedentariness"),
                DeclarationHandle.Create(Module + ".four_family_sedentariness"),
                H("Four-factor classification"),
                StatementSource.FromAuthor(F.Disp(F.Seq(QOrders(), F.Sp, Par(F.Seq(F.Id("T"), F.Sp, F.Land, F.Sp, F.Id("C"), F.Sp, F.Land, F.Sp, Orders("P"))), F.Sp, F.Rightarrow, F.Sp, Par(F.Seq(Par(F.Seq(AtVertices(), F.Sp, Call("S", Orders("B"), F.Id("u")))), F.Sp, F.Leftrightarrow, F.Sp, Orders("H"))), F.Sp, F.Land, F.Sp, Par(F.Seq(Par(F.Seq(AtVertices(), F.Sp, Call("S", Orders("D"), F.Id("u")))), F.Sp, F.Leftrightarrow, F.Sp, Orders("H")))))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary")),
                Blocks(Paragraph(Text("The statement uses the hypotheses and conventions above."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula QOrders() => F.Seq(F.Forall, F.Sp,
        F.Id("a"), F.Comma, F.Id("b"), F.Comma, F.Id("c"), F.Comma, F.Id("d"), F.Sp,
        F.InMacro, F.Sp, F.Seq(F.Mathbb, F.Grp(F.Id("N"))), F.Comma);
    private static Formula Orders(string name) => Call(name, F.Id("a"), F.Id("b"), F.Id("c"), F.Id("d"));
    private static Formula Par(Formula value) => F.Seq(F.Open, value, F.Close);
    private static Formula AtVertices() => F.Seq(F.Forall, F.Sp, F.Id("u"),
        F.Sp, F.InMacro, F.Sp, Orders("V"), F.Comma);
}
