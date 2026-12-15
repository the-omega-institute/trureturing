using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BalancedDoubleStars;

internal sealed class ColoringCertificatesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/BalancedDoubleStars/ColoringCertificates.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordering and clause semantics for colorings that avoid the balanced double star.",
        H("Normalizing an avoiding coloring"),
        Blocks(
            Describe.Lean(DescribeId.Create("balanced-double-star-normalized-exclusion"),
                DeclarationHandle.Create(Prefix + "exclude_of_normalized"),
                H("Reduction to normalized colorings"),
                StatementSource.FromAuthor(Disp(Reduction)),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An avoiding coloring fails the center-pair criterion for every color and pair. "
                    + "Take a lexicographically least edge string among the avoiding colorings. "
                    + "Relabeling vertices or colors preserves avoidance. Comparing the least string "
                    + "with its transpositions orders the incident color sequences of two vertices "
                    + "and places the first occurrence of each color before those of larger colors. "
                    + "The edge labels, degree counters and common-neighbor tests then give "
                    + "a valuation for the finite coloring clauses."))), DescribeRole.Theorem))));

    private static Formula Reduction => new Formula.Bind(FormulaQuantifier.ForAll,
        FormulaIdentifier.Create("a"), Seq(Mathbb, Grp(F.Id("N"))),
        Seq(Open,
            Bind("chi", Seq(Call("Bad", Chi), Rightarrow, Sp, Call("SwapOrder", Chi), Rightarrow, Sp,
                Call("ColorPrecedence", Chi), Rightarrow, Sp, F.Id("False"))),
            Close, Rightarrow, Sp, Bind("chi", Seq(Call("Bad", Chi), Rightarrow, Sp, F.Id("False")))));

    private static Formula Chi => F.Id("chi");
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula Bind(string name, Formula body) => new Formula.Bind(
        FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), Call("Coloring", F.Id("a")), body);
}
