using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.ZeroCyclicEqualization;

internal sealed class KawabeInsertionFlowDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A literal simultaneous zero insertion vector equalizes the two words exactly when an aligned integral balance is satisfied.",
        H("Common insertion as integral flow"),
        Blocks(
            Describe.Lean(DescribeId.Create("kawabe-insertion-flow-law"),
                DeclarationHandle.Create("D5/S1/Words/ZeroCyclicEqualization/KawabeInsertionFlow.equalizes_iff_feasible"),
                H("Common insertion as integral flow"),
                StatementSource.FromAuthor(Disp(Seq(Seq(Open, new Formula.Apply(F.Id("Equalizes"), [F.Id("u"), F.Id("v"), F.Id("x")]), Close), Sp, Iff, Sp, Seq(Open, Seq(Open, Seq(Exists, Sp, F.Id("r"), Comma, Sp, Seq(Open, new Formula.Apply(F.Id("Feasible"), [new Formula.Apply(F.Id("alignedGraph"), [F.Id("w"), F.Id("u"), F.Id("v"), F.Id("r")]), new Formula.Apply(F.Id("alignedDemand"), [F.Id("u"), F.Id("v"), F.Id("r")]), F.Id("x")]), Close)), Close), Close)))),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/WordFactorizations/kawabe2026zerocyclicequalization")),
                Blocks(Paragraph(Text("Let u and v have the same positive weight w. The vector x maps Fin n to the natural numbers, and its integer-valued version is used in the feasible-flow predicate. Equalizes expands both words using x, appending x(t) zeros after original position t in both, and requires a cyclic rotation. The offset r lies in Fin w. In the aligned graph, each original position labels one edge and each coordinate of x is the flow on that edge. The aligned demand is the difference of the rotated original zero-gap counts."))),
                DescribeRole.Theorem))));
}
