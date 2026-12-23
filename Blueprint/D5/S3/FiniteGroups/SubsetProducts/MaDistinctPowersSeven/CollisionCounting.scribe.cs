using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven;

internal sealed class MaSevenCollisionCountingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counting collisions in modular assignments.",
        H("Counting collisions in modular assignments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ma-seven-pairs"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.pairs"),
                H("pairs"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The comparison pairs are distinct indices in strictly increasing order."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ma-seven-pairweight"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.pairWeight"),
                H("pairWeight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The pair weight counts distinct ordered coefficient positions that collide at the two compared inputs."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ma-seven-arrange-large5"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.arrange_large5"),
                H("arrange_large5"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a modulus at least 49 coprime to 210, cross-products lift to natural-number equalities. The five-coefficient block has no repeated ratio for distinct ordered positions, so collision counting supplies a valid permutation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-seven-consecutive6"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.consecutive6"),
                H("consecutive6"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The large-order six-element exponent block is 2 through 7."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ma-seven-producttable"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.productTable"),
                H("productTable"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each entry multiplies a coefficient by a generator coordinate in the full residue ring."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ma-seven-ratiomultiplicity"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.ratioMultiplicity"),
                H("ratioMultiplicity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The multiplicity counts distinct ordered exponent positions with the prescribed cross-product equality."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ma-seven-sameratio"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.sameRatio"),
                H("sameRatio"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Boolean tests a prescribed ratio in either orientation by cross multiplication."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ma-seven-pairweight-le-ratiomultiplicity"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.pairWeight_le_ratioMultiplicity"),
                H("pairWeight_le_ratioMultiplicity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If the cross-products are below the modulus, one colliding assignment bounds the complete pair weight by its rational ratio multiplicity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-seven-arrange-of-modular-weight"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.arrange_of_modular_weight"),
                H("arrange_of_modular_weight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For n + 2 positions, a total pair weight strictly below (n + 2)(n + 1) yields an injective scaled permutation."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-seven-multiplieredges"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.multiplierEdges"),
                H("multiplierEdges"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An unordered edge records a multiplier relation in either orientation between the two indexed coordinates."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ma-seven-card-multiplieredges-le"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.card_multiplierEdges_le"),
                H("card_multiplierEdges_le"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Injective coordinates give at most one outgoing directed edge per index. Sorting endpoints covers the unordered multiplier edges."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-seven-sum-multiplieredges-indicator"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.sum_multiplierEdges_indicator"),
                H("sum_multiplierEdges_indicator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Summing the indicator over increasing index pairs counts each unordered multiplier edge once."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-seven-mem-multiplieredges-of-collision"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.mem_multiplierEdges_of_collision"),
                H("mem_multiplierEdges_of_collision"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A modular collision identifies the ratio multiplier of the two coefficient positions and hence supplies a directed edge."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-seven-arrange-large6"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/CollisionCounting.arrange_large6"),
                H("arrange_large6"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For distinct unit coordinates at a modulus at least 49 coprime to 210, the six-coordinate collision mass is at most 27. The strict bound below 30 yields the exponent assignment."))),
                DescribeRole.Theorem))));
}
