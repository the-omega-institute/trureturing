using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergThirteenPartDyckDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergThirteenPartDyck.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Thirteen-slot subsets have cyclic Dyck coordinates and a checked local Gaussian quotient.",
        H("Cyclic Dyck coordinates for thirteen slots"),
        Blocks(
            Describe.Lean(DescribeId.Create("local-subset"), DeclarationHandle.Create(Owner + "Local"),
                H("Local cuts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The increasing list of k occupied slots in 0 through 12 "
                    + "marks the east steps of a word with 13−k north steps."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cyclic-dyck-coordinates"),
                DeclarationHandle.Create(Owner + "orbitEquiv"),
                H("Dyck representative and phase"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Give north steps height increment k and east steps increment k−13. "
                    + "For 1≤k≤12 the thirteen starting heights have distinct residues modulo thirteen. "
                    + "Cut the word at its minimum height and rotate. The phase is the inverse rotation, "
                    + "represented by an integer from zero through twelve. The finite check verifies "
                    + "both inverses on the full set of local cuts and representative-phase pairs."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ferrers-weight"), DeclarationHandle.Create(Owner + "weight"),
                H("Coarea and dinv"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The column above an east step has height 13−k minus the number "
                    + "of north steps before that east step. Coarea counts all cells. A cell with arm A "
                    + "and leg L contributes to dinv when (13−k)A≤k(L+1) and kL<(13−k)(A+1). "
                    + "These are the conventions of Garsia, Leven, Wallach and Xin, arXiv:1501.00631v1, p. 20."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("raw-rank-census"), DeclarationHandle.Create(Owner + "raw_weight_sum"),
                H("Ordinary rank census"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Subtract the sum of the k least slots from the sum of the occupied "
                    + "slots. The monomials of these ranks sum to the Gaussian polynomial G(13,k). "
                    + "The degree lists are compared using evaluation at a radix greater than either list length. "
                    + "Successive remainders and quotients recover every coefficient without carries."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("dyck-quotient-census"), DeclarationHandle.Create(Owner + "dyck_weight_sum"),
                H("Dyck weight census"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum of q raised to coarea plus dinv over the representatives, "
                    + "multiplied by the thirteen-term geometric series, equals G(13,k). The check adds "
                    + "phases zero through twelve to each representative weight and compares the resulting "
                    + "degree multiset with the one built by q-Pascal."))), DescribeRole.Theorem))));
}
