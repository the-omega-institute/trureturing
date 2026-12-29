using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;
internal sealed class StirlingExpandedOrbitSeedDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "StirlingExpandedOrbitSeed", H("Expanded Stirling displacement orbit obstruction seed"), Blocks(
            Paragraph(Text("Exact order-six seed fibre under the actual parking readout; even the unguarded translated block substitution cannot connect the seed. Generic block-move reflection through the smallest-label shell is separately stated.")),
            Describe.Lean(DescribeId.Create("expanded-search-exact"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingExpandedOrbitSeed.expanded_search_exact"),
                H("Exact finite expanded seed search"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact finite expanded seed search for the actual Stirling word and displacement predicates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("expanded-fibre-exact"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingExpandedOrbitSeed.expanded_fibre_exact"),
                H("Actual complete two-word order-six fibre"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual complete two-word order-six fibre for the actual Stirling word and displacement predicates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("expanded-no-raw-move"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingExpandedOrbitSeed.expanded_no_raw_move"),
                H("Absence of natural cross-moves"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Absence of natural cross-moves for the actual Stirling word and displacement predicates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("expanded-zero-pattern"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingExpandedOrbitSeed.expanded_zero_pattern"),
                H("No late double zero in expanded seed"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("No late double zero in expanded seed for the actual Stirling word and displacement predicates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("expanded-avoid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingExpandedOrbitSeed.expanded_avoid"),
                H("Both seed words avoid translated six-position patterns"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Both seed words avoid translated six-position patterns for the actual Stirling word and displacement predicates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("avoid-no-block-move"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingExpandedOrbitSeed.avoid_no_blockMove"),
                H("Avoidance prevents every block substitution"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Avoidance prevents every block substitution for the actual Stirling word and displacement predicates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shell-block-move-reflect"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingExpandedOrbitSeed.shell_blockMove_reflect"),
                H("Unguarded six-position move reflects through smallest shell"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Unguarded six-position move reflects through smallest shell for the actual Stirling word and displacement predicates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("expanded-seed-move-rigid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingExpandedOrbitSeed.expanded_seed_move_rigid"),
                H("Expanded move rigidity of actual seed fibre"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Expanded move rigidity of actual seed fibre for the actual Stirling word and displacement predicates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shell-expanded-move-reflect"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Parking/StirlingExpandedOrbitSeed.shell_expandedMove_reflect"),
                H("Expanded move reflection through smallest-label shell"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All three natural moves and the unguarded local block substitution reflect between distinct shell endpoints."))), DescribeRole.Theorem)
        )));
}

