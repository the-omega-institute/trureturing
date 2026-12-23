using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.FractalExcitation;

internal sealed class FractalExcitationSeparatedSyndromeDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S1/Dynamics/Symbolic/FractalExcitation/SeparatedSyndrome.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SpinModels/perkovicplacke2026linearconstraints");

    private static Formula Id(string name) => F.Id(name);
    private static Formula Line(params Formula[] parts) =>
        Seq([.. parts.SelectMany((part, i) => i == 0 ? new[] { part } : new[] { Sp, part })]);

    private static Formula Call(string name, params Formula[] arguments) =>
        Seq(Operatorname, Grp(Id(name)), Open,
            Seq([.. arguments.SelectMany((argument, i) =>
                i == 0 ? new[] { argument } : new[] { Comma, Sp, argument })]), Close);

    private static Formula Mul => Cdot;

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An image obstruction for one separated syndrome block bounds the support of every finite preimage.",
        H("Finite preimages of separated syndromes"),
        Blocks(
            Paragraph(Text("An input term contributes a finitely supported output. Join two terms in a proposed preimage when their outputs share a nonzero labelled coefficient. At any output coordinate the graph puts all nonzero contributors in the same component.")),
            Paragraph(Text("The bit, check, block-index, and position types are arbitrary, and coefficients form an additive commutative monoid. "
                + "The natural-valued distance vanishes on the diagonal and satisfies the triangle inequality. Every single input term has output diameter at most L. "
                + "The finitely many labelled blocks are pairwise at distance at least gap > 0, and one block is outside the image of the additive map. "
                + "The estimate applies to every finite Q whose image is their sum.")),
            Describe.Lean(
                DescribeId.Create("separated-preimage-bound"),
                DeclarationHandle.Create(Owner + "separated_preimage_bound"),
                H("A separated sum forces a long support path"),
                StatementSource.FromAuthor(Disp(Line(Id("gap"), Le, Id("L"), Mul, Call("card", Call("supp", Id("Q")))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Select the components that touch the obstructed block. If every path is too short to reach another block, restricting the input to the selected components gives a preimage of the obstructed block. Along a simple path, the cost is at most the single-term output diameter times the number of visited input terms. The latter is bounded by the support cardinality of the proposed preimage."))),
                DescribeRole.Theorem))));
}
