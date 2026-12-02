using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.WachsWeakOrder;

internal sealed class WachsLatticeDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Permutation/WachsWeakOrder/Lattice.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/brentisentinelli2022wachs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The lattice of odd Wachs permutations", H("The lattice of odd Wachs permutations"),
        Blocks(
            Describe.Lean(DescribeId.Create("wachs-lattice-exists-leftweak-meet"),
                DeclarationHandle.Create(Root + "exists_leftWeak_meet"), H("Greatest Wachs lower bounds"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Choose a Wachs common lower bound with maximum inversion count. Its join with any other common lower bound stays below both inputs. Maximality makes that join equal to the chosen lower bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wachs-lattice-oddwachslattice"),
                DeclarationHandle.Create(Root + "oddWachsLattice"), H("The induced order is a lattice"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The lattice order compares positions by inversion inclusion on the Wachs subtype."))), DescribeRole.Definition))));
}
