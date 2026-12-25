using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class SubsetCeilingGarblingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Labelled subset same-ceiling Blackwell rigidity", H("Exact Blackwell comparison on common feasible latent sizes"), Blocks(
            Describe.Lean(DescribeId.Create("same-ceiling-labelled-garbling-identity"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetCeilingGarbling.same_ceiling_labelled_garbling_identity"),
                H("Every observable labelled garbling row is identity at a common submaximal ceiling"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For actual finite labelled subsets and arbitrary real stochastic postprocessing, the source has no positive weight above D and the target weight at D is positive. On the common feasible latent sizes T through N with T at most D and D below N, the full exact simulation equations force every observable row to be identity and every source weight to be proportional to the target weight. The proof chooses a feasible mask separating any false label, obtains equal normalization ratios on D and D+1, and subtracts the exact incidence equations on two masks differing by one site to eliminate every strict-subset route. No permutation averaging is used."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("same-ceiling-garbling-iff-proportional"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/SubsetCeilingGarbling.same_ceiling_garbling_iff_proportional"),
                H("Complete same-ceiling Blackwell criterion without equal minimum support"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the actual finite normalization identity and a positive target weight within the common minimum, a real stochastic labelled postprocessing exists exactly when the observation weights are positively proportional on the entire carrier. The converse constructs the actual identity decoder, including the originally unobservable rows. This eliminates the equal-minimum hypothesis for the submaximal-ceiling antichain; the separate physical excess schedule coefficient identification remains written mathematics."))), DescribeRole.Theorem))));
}
