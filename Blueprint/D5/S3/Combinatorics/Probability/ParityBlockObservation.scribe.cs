using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class ParityBlockObservationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Parity-block ambiguity for actual controlled observations",
        H("Explicit disjoint parity laws and separate readout cancellation"), Blocks(
            Describe.Lean(DescribeId.Create("parity-laws-disjoint"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/ParityBlockObservation.parity_laws_disjoint"),
                H("The even and odd parity halves are distinct disjoint probability laws"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On a finite binary factor cube with a specified factor, give even and odd assignments the respective mass two divided by the number of assignments. A single factor flip is an involution interchanging parity. Summing under this permutation gives equal total mass in the two halves; their combined mass is two. Hence the two nonnegative laws each have total mass one. Their supports are pointwise disjoint, and the zero assignment separates the two laws. This is a concrete signed trade, not a support rank assertion."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("insensitive-push-eq"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/ParityBlockObservation.insensitive_push_eq"),
                H("Omitting a binary factor gives exact parity cancellation in every readout fibre"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Any readout map invariant under flipping one specified binary factor has equal pushforward arrays for the even and odd parity laws. The proof changes variables in the literal finite fibre sums by the flip permutation and uses the pointwise interchange of the two laws. Thus no approximation, equality of signatures alone or pre-assumed kernel membership is used."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-block-menu-ambiguity"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/ParityBlockObservation.actual_block_menu_ambiguity"),
                H("Every separate block-factor readout missing a factor has the same actual positive-horizon law"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A block assignment maps each physical coordinate to a binary factor, and each controlled readout may be an arbitrary function of its selected factor values. If each readout has a factor absent from all of its selected coordinates, flipping that factor leaves the readout unchanged. The fibre cancellation theorem then gives equality of the pushes, and the actual controlled-meet equality criterion gives equality of the full separate positive-horizon observations. The omitted factor can differ between readouts. This is the constructive ambiguity direction for block parity trades. Arbitrary-menu minimum support and the classification of every minimal trade are separate written theorems, not claimed by this module."))),
                DescribeRole.Theorem))));
}
