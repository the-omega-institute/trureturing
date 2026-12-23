using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaTail;

internal sealed class InverseOrdinateMassDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Weil/ZetaTail/InverseOrdinateMass";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The strict inverse-ordinate reference mass has a compact-uniform two-term estimate.",
        H("Reference mass in inverse ordinate coordinates"),
        Blocks(
            Describe.Lean(DescribeId.Create("inverse-ordinate-mass-two-terms"),
                DeclarationHandle.Create(Gid + ".referenceLaw_inverseOrdinateMass_twoTerms"),
                H("Uniform expansion down to the zero endpoint"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Weil/brent2021accurate")),
                Blocks(
                    Paragraph(Text(
                        "Fix A > 0, let M be firstLiMass, and write F_G(x) for (G/log G) "
                        + "times the reference mass of {u > 0 : G/u < x}. For all sufficiently large G, "
                        + "uniformly for x in [0,A], F_G(x) equals x/(πM) plus "
                        + "[x(1 − log(2π)) − x log x]/(πM log G) up to C_A log G/G.")),
                    Paragraph(Text(
                        "At x > 0, the preimage is the open ray (G/x,∞). At x = 0, the event is empty "
                        + "and both terms vanish. After rescaling, the absolute remainder is at most "
                        + "a constant times (x log G − x log x)²/(G log G). Continuity of x log x on "
                        + "[0,A] gives a common bound and the stated error. The estimate leaves the limiting signed-profile "
                        + "optimization open."))),
                DescribeRole.Theorem))));
}
