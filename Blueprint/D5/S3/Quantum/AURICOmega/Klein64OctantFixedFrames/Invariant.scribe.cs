using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames;

internal sealed class Klein64OctantInvariantDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Simultaneous permutations of the four vertex labels act on both labeled sheets.",
        H("Two sectors of an octant-invariant density"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-sectors"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.sectors_recover"),
                H("Unique constant and orthogonal sectors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every invariant real eight-by-eight matrix is uniquely determined by its two two-by-two matrices. The first acts in the constant direction of the vertex labels. The second acts on the three-dimensional orthogonal complement."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sector-positivity"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.combined_posSemidef"),
                H("Positivity of the two sectors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The eight-slot matrix is positive semidefinite exactly when both two-by-two sectors are positive semidefinite. An orthogonal Walsh matrix separates the constant direction from the three orthogonal directions."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("retained-entries"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.retain_entries"),
                H("Retention in the physical basis"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Retention keeps each diagonal entry and multiplies each off-diagonal entry by the supplied retention factor."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("sector-recurrence"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.normalized_sector_recurrence"),
                H("Normalized square in the two sectors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Both sectors are dephased toward the same matrix of physical occupations. Their squares act separately and are divided by the sum of the constant-sector square trace and three times the orthogonal-sector square trace."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("density-closure"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.normalized_beat_density"),
                H("The normalized square is a density precisely for a nonzero retained matrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an invariant real symmetric input, the normalized square is invariant, positive semidefinite and of trace one exactly when the retained matrix is nonzero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("address-orbits"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.ordered_address_orbits"),
                H("Classes of ordered addresses"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two ordered addresses are related by a simultaneous vertex permutation exactly when they agree on both ordered sheet labels and on whether the two vertex labels match."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("eight-classes"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.all_eight_address_classes"),
                H("Eight address classes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each of the four ordered pairs of sheets has a class with equal vertex labels and a class with distinct vertex labels. Both classes occur."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("address-probabilities"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.ordered_address_probabilities"),
                H("The probability of an individual address"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An address has probability given by the square of its retained entry divided by the square trace. For equal vertex labels the entry is one fourth of the constant-sector entry plus three fourths of the orthogonal-sector entry. For distinct labels it is one fourth of their difference."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("probability-sum"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant.address_probabilities_sum"),
                H("Total address probability"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a real symmetric frame, the sum over all ordered addresses is one exactly when the retained matrix is nonzero. The square trace is the sum of squared retained entries."))),
                DescribeRole.Theorem))));
}
