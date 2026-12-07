using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Steiner;

internal sealed class LinWeightedStarKernelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Steiner/LinWeightedStarKernel.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Estimation/lin2026randomsubtreelengths");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first-pair sum and ordered tail determine a signed mixture on a sufficiently small palette.",
        H("Identifying weighted-star mixtures"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("pair-tail-injective"), DeclarationHandle.Create(Prefix + "law_injective"),
                H("Identifiability from the first pair and ordered tail"), StatementSource.FromAuthor(Disp(LawInjectiveFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Write m for the palette size and n = r + 2 for the number of leaves. A profile is a sorted tuple of n palette indices. Each ordering permutes the distinct leaf vertices uniformly, including when their lengths agree. The reading consists of the sum of the first two lengths and the remaining lengths in order.")),
                    Paragraph(Text("Choose a profile in the support of the difference of the two masses which maximizes the sum of the powers 3^i of its indices i. The palette bound forces two indices to be equal or consecutive. Put those leaves first. For a different profile with the same reading, the tail agrees and its first pair must have a larger maximum index. The score of that pair then exceeds the score of the chosen pair. Only the chosen profile can contribute a nonzero mass at this reading."))),
                DescribeRole.Theorem))));

    private static Formula LawInjectiveFormula() =>
        WhenOrdered(Implies(Cutoff(), Call("Injective", Call("law", P))));

    private static Formula Id(string name) => DefinitionDsl.Id(name);

    private static Formula P => Id("palette");

    private static Formula Le(Formula a, Formula b) =>
            new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);

    private static Formula Logic(Formula a, FormulaLogicOperator op, Formula b) =>
            new Formula.Logic(a, op, b);

    private static Formula Implies(Formula a, Formula b) => Logic(a, FormulaLogicOperator.Implies, b);

    private static Formula WhenOrdered(Formula body) => Implies(Call("StrictMono", P), body);

    private static Formula Cutoff() => Le(Id("m"), Subtract(Multiply(Num(2), Id("n")), Num(2)));
}
