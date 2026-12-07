using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersFour;

internal sealed class MaLocalPowersDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Power separation within generator classes of size two, three or four.",
        H("Power separation within generator classes of size two, three or four"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ma-localpowers-coprime-of-bound"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersFour/LocalPowers.coprime_of_bound"),
                H("coprime_of_bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every positive exponent through n + 1 is coprime to the element order under the corresponding order exclusion."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-localpowers-order-gt-one-of-distinct-generators"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersFour/LocalPowers.order_gt_one_of_distinct_generators"),
                H("order_gt_one_of_distinct_generators"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two distinct generators of the same cyclic subgroup force that subgroup to have order greater than one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-localpowers-cyclic-coordinates"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersFour/LocalPowers.cyclic_coordinates"),
                H("cyclic_coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Distinct generators have distinct unit coordinates modulo the full common order. Equality between their powers is equivalent to equality of the corresponding scaled coordinates."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-localpowers-zpowers-pow-of-bound"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersFour/LocalPowers.zpowers_pow_of_bound"),
                H("zpowers_pow_of_bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/ma2026distinctpowers")),
                Blocks(Paragraph(Text("Every allowed exponent is coprime to the element order and preserves its cyclic subgroup."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-localpowers-arrange-pair"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersFour/LocalPowers.arrange_pair"),
                H("arrange_pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/ma2026distinctpowers")),
                Blocks(Paragraph(Text("Both endpoint assignments failing would force the common element order to divide the difference of the squared exponents."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-localpowers-arrange-triple"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersFour/LocalPowers.arrange_triple"),
                H("arrange_triple"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/ma2026distinctpowers")),
                Blocks(Paragraph(Text(
                    "The prime-divisor bounds make the three consecutive exponents distinct units modulo the full generator order. "
                    + "Their products with the three distinct generator coordinates form a Latin array over that unit group. "
                    + "The order-three transversal supplies a permutation whose selected products stay distinct modulo the full order. "
                    + "The generator coordinates transfer this permutation back to the original powers."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-localpowers-arrange-four"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersFour/LocalPowers.arrange_four"),
                H("arrange_four"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/ma2026distinctpowers")),
                Blocks(Paragraph(Text("Coordinates in the units modulo the common order transfer the modular four-block assignment to the original group."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-localpowers-order-four-obstruction"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersFour/LocalPowers.OrderFourObstruction"),
                H("OrderFourObstruction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/FiniteGroups/ma2026distinctpowers")),
                Blocks(Paragraph(Text(
                    "`OrderFourObstruction : Prop` is the proposition "
                    + "`∀ {α : Type} (B : Fin 4 → Fin 4 → α), MaLatin.Latin B → "
                    + "MaLatin.Rainbow B ∨ MaLatin.EqualColumns B ∨ MaLatin.Motif B`. "
                    + "It says that every such Latin array has a rainbow transversal, equal column symbol sets, "
                    + "or the specified motif. The implicit label type `α` ranges over `Type` at universe zero."))),
                DescribeRole.Definition))));
}
