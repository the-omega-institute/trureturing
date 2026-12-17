using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.Spikes;

internal sealed class MoralesTipDeletionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/Spikes/MoralesTipDeletion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The explicit six-leg representation supplies the ranks and dependent transversals for the characteristic argument.",
        H("The column matroid of the twelve endpoints"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("tip-deleted-spike-matroid"),
                DeclarationHandle.Create(Module + ".matroid"),
                H("The spike after deleting the tip column"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The first five a-columns are the first five coordinate vectors. The sixth is their negative "
                            + "sum. The last coordinate vector is the tip direction, and each b-column is the corresponding "
                            + "a-column plus its field parameter times that direction. The twelve columns define the matroid "
                            + "on the two endpoints of each of six legs."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("explicit-endpoint-span-ranks"),
                DeclarationHandle.Create(Module + ".endpointRanks"),
                H("Dimensions of the endpoint column spans"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A full leg has dimension two, a pair of distinct legs meeting either anchor has dimension "
                            + "three, and a triple containing both anchors has dimension four. Joining an endpoint to the first "
                            + "anchor span gives dimension three, with the second anchor used for endpoints of the first."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("second-endpoints-base"),
                DeclarationHandle.Create(Module + ".allB_isBase"),
                H("The all-second transversal is a basis"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The six second endpoints have independent columns. Their span and the total ground have rank "
                            + "six, so their set is a matroid basis."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("all-first-transversal-dependent"),
                DeclarationHandle.Create(Module + ".allA_dep"),
                H("The all-first transversal is dependent"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The six first endpoint columns sum to zero. The resulting nontrivial dependence survives the "
                            + "deletion of the tip column."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pair-switch-transversal-dependent"),
                DeclarationHandle.Create(Module + ".switch_dep"),
                H("The three transversals that switch one pair are dependent"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Keep the first endpoints in one of the three designated leg pairs and choose second endpoints "
                            + "on the other two pairs. The four selected field parameters sum to zero, so the selected columns "
                            + "are dependent."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tip-deletion-characteristic"),
                DeclarationHandle.Create(Module + ".ringChar_eq_two"),
                H("Every representation of the tip deletion has characteristic two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The concrete span ranks transfer to matroid ranks. Independence of the all-second "
                            + "transversal and the four dependent transversals supply the remaining hypotheses of "),
                        Ref("D5/S3/Combinatorics/Matroids/Spikes/MoralesMatroidBridge.ringChar_eq_two_of_endpointRanks"),
                        Text(". The conclusion holds for any field and ambient vector space carrying a representation of this "
                            + "matroid."))),
                DescribeRole.Theorem))));
}
