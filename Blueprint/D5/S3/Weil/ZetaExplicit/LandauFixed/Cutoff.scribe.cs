using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaExplicit.LandauFixed;

internal sealed class CutoffDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Weil/ZetaExplicit/LandauFixed/Cutoff.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fixed-base inclusive Landau limit.",
        H("The fixed-base inclusive Landau limit"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("landau-fixed-actual-cutoff"),
                DeclarationHandle.Create(Owner + "actual_fixed_phase_tendsto"),
                H("The fixed-base coefficient at an inclusive cutoff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Weil/gonek1985landau")),
                Blocks(
                    Paragraph(Text(
                        "Fix a real x>1. Sum exp(i*Im(rho)*log(x)) with analytic "
                        + "multiplicity over all nontrivial zeta zeros with 0<Im(rho)<=H. "
                        + "The sum divided by H tends to -Lambda_R(x)/(2*pi*sqrt(x)), "
                        + "where Lambda_R is the von Mangoldt function extended by zero "
                        + "at noninteger real arguments.")),
                    Paragraph(Text(
                        "The exact rectangle identity retains the signed main term. "
                        + "On the right edge at real part 2, only the frequency zero "
                        + "survives. The reflected left edge, the fixed bottom, and the "
                        + "square-logarithmic top bound contribute zero after division by H. "
                        + "A zero-free height in [H,H+2] suffices. The transfer to H "
                        + "crosses O(log(H+9)) total multiplicity and includes zeros "
                        + "at the endpoint H.")),
                    Paragraph(Text(
                        "The frozen riemannHypothesis in D5.S3.Zeros.GRH supplies "
                        + "Re(rho)=1/2, so x^rho is sqrt(x) times the ordinate phase. "
                        + "Gonek's equation (1) gives the "
                        + "fixed-base coefficient. The limit keeps x fixed as H grows."))),
                DescribeRole.Theorem))));
}
