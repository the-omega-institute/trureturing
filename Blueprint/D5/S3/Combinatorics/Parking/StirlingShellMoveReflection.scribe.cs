using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;
internal sealed class StirlingShellMoveReflectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "StirlingShellMoveReflection", H("Smallest-label shell reflects all three designated raw moves"), Blocks(
            Describe.Lean(DescribeId.Create("shell-swap-reflect"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_swap_reflect"),
                H("Nontrivial shell transposition reflects to an actual interior raw move"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Distinctness excludes identity and the shell head forces both transposed labels above 1. Decrementing the labels and commuting the maps yields the actual raw interior transposition."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shell-reloc-inner"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_reloc_inner"),
                H("Entire inner interval relocation reflects at its interior gap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("First and last designated indices shift by one. The extracted block is nonempty and has no label 1. Consequently reinsertion at either exterior gap cannot produce a shell. At any remaining gap the exact block, rest and reinsertion formula descends to the interior."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shell-exchange-inner"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_exchange_inner"),
                H("Entire disjoint inner interval exchange reflects literally"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The four designated indices shift by one, preserving the left-to-right disjointness guard. The five slices in the actual exchange formula then commute with translation and the outer shell."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shell-raw-move-reflect"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingShellMoveReflection.shell_raw_move_reflect"),
                H("All nontrivial raw moves between shells reflect to actual Stirling interior raw moves"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Stirling count condition makes every designated interior label present and all interior labels positive. Outer-label relocation is the whole-word identity; the enclosing interval cannot be exchanged with a disjoint inner interval. The remaining three literal operations descend by the preceding proofs. Forced inverse displacement and shell-fibre rigidity are separate results."))), DescribeRole.Theorem)
        )));
}
