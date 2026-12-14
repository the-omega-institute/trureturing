using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BalancedDoubleStars;

internal sealed class ThreeLeafExclusionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/BalancedDoubleStars/ThreeLeafExclusion.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/khamsehsafareh2026doublestars");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The balanced double star with three leaves per center in a three-colored complete graph.",
        H("A spanning double star on 8 vertices"),
        Blocks(
            Describe.Lean(DescribeId.Create("balanced-double-star-three-leaf-avoiding-coloring"),
                DeclarationHandle.Create(Prefix + "claim"), H("Avoiding coloring"),
                StatementSource.FromAuthor(Disp(new Formula.Bind(FormulaQuantifier.Exists,
                    FormulaIdentifier.Create("chi"), Call("Coloring", D(3)),
                    Seq(Neg, Call("HasSpanningCopy", F.Id("chi")))))),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(
                    "The quantified labeling assigns one of three colors to each edge. "
                    + "A copy spans the host and its edges omit at least one color."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("balanced-double-star-three-leaf-exclusion"),
                DeclarationHandle.Create(Prefix + "result"), H("Every coloring contains a copy"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, F.Id("claim")))),
                AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(
                    "A normalized avoiding coloring would satisfy the edge, degree, "
                    + "common-neighbor and order clauses. The resolution certificate derives "
                    + "the empty clause from these same clauses. Hence every coloring admits "
                    + "a pair of centers and an omitted color for the spanning copy."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
