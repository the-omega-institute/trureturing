using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaTail;

internal sealed class PositiveOrdinateStrictMassDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Weil/ZetaTail/PositiveOrdinateStrictMass";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict positive-ordinate probability tails have a two-term expansion.",
        H("Strict probability tails of positive zeta ordinates"),
        Blocks(
            Describe.Lean(DescribeId.Create("positive-ordinate-strict-mass-two-terms"),
                DeclarationHandle.Create(Gid + ".referenceLaw_strictMass_twoTerms"),
                H("Strict tail probability of the corrected reference measure"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Weil/brent2021accurate")),
                Blocks(
                    Paragraph(Text(
                        "Write M for firstLiMass. There exist G₀ > 1 and C ≥ 0 such that "
                        + "for every G ≥ G₀, the absolute difference between the reference "
                        + "measure of (G,∞) and [log(G/(2π))+1]/(πMG) "
                        + "is at most C(log G)²/G².")),
                    Paragraph(Text(
                        "Integrate the identity 1/u² = ∫ from u to infinity of 2/t³ dt "
                        + "over u > G. Tonelli gives the count on (G,t] inside the integral. "
                        + "The cumulative count residual enters through its difference at t and G. "
                        + "The two residual terms have integrable logarithmic-square bounds. "
                        + "The smooth count integrates explicitly to the stated main term. "
                        + "Replacing u² by u²+1/4 introduces a relative error at most 1/(4G²). "
                        + "The interval (G,t] excludes any atom at the cutoff G."))),
                DescribeRole.Theorem))));
}
