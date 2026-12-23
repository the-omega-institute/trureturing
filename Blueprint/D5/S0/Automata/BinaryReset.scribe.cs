using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Automata;

internal sealed class BinaryResetDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S0/Automata/BinaryReset.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bound deletion-minimal binary reset lengths using permutation orders.",
        H("How a shortest reset bounds every minimal reset"),
        Blocks(
            Describe.Lean(DescribeId.Create("landau"), DeclarationHandle.Create(Owner + "landau"),
                H("Order of a permutation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Among permutations on a fixed number of states, take the largest order. Each unary transition acts as a permutation on its periodic points. Fixing the remaining points extends this action to a permutation on the original state space."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("resets"), DeclarationHandle.Create(Owner + "Resets"),
                H("Synchronization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Apply the word starting at each state of a complete binary automaton. A reset has singleton image, independently of the start state and accepting set."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("minimal"), DeclarationHandle.Create(Owner + "Minimal"),
                H("Scattered deletion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A minimal reset admits no shorter resetting subsequence. The deleted letters may occupy several disjoint intervals."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("lengths"), DeclarationHandle.Create(Owner + "lengths"),
                H("Attained lengths"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix the number of states and the shortest reset length. Collect the lengths of all minimal resets across all such machines."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("longest"), DeclarationHandle.Create(Owner + "longest"),
                H("Extremal length"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take the supremum of the attained lengths in the natural numbers. The empty class gives zero. Boundedness is needed to recover a largest element for a nonempty class."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Owner + "result"),
                H("Bounding the longest minimal reset"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix a shortest reset of length at least three. If a minimal reset contains it as a subsequence, their lengths agree. Otherwise match greedily until the first missing letter. Each intervening block uses just the other letter. The first block can be shortened once the image stabilizes and the last once the action on the periodic points is injective. Each has length at most the number of states minus one. In an interior block the entire map repeats after a permutation period. At most the threshold minus two such blocks pay for that period. Adding the matched letters gives the stated bound and hence attainment in every nonempty class."))),
                DescribeRole.Theorem))));
}
