using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.DefectMoments;

internal sealed class PetzHelstromInteriorTrajectoryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/DefectMoments/PetzHelstromInteriorTrajectory";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The interior entropy-loss trajectory.",
        H("The interior entropy-loss trajectory"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("relativeentropyloss-mixture-div-sq-eq-integral-helstromgap-of-support"),
                DeclarationHandle.Create(Module + ".relativeEntropyLoss_mixture_div_sq_eq_integral_helstromGap_of_support"),
                H("The affine change of threshold"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Divergence/frenkel2023integral")),
                Blocks(Paragraph(Text(
                        "Let T be a positive trace-preserving complex-linear map between matrix algebras on arbitrary finite index "
                        + "types. Let R and X be positive semidefinite, with ker X⊆ker R and ker T(X)⊆ker T(R). For every 0<t<1 put "
                        + "Rₜ=(1−t)X+tR. The gap function u↦H(u)/(1−t+tu) is integrable over u>0, where H(u) is the difference of the "
                        + "positive-part traces of R−uX and T(R)−uT(X). Its integral is the real trace-log loss of Rₜ relative to X "
                        + "under T, divided by t². The change of variables y=1−t+tu uses the vanishing of the gap at nonpositive u."))),
                DescribeRole.Theorem))));
}
