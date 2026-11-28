using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.TestFunctions;

internal sealed class ExteriorDirichletEnergyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/TestFunctions/ExteriorDirichletEnergy.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A support-volume constraint gives a uniform lower bound for a radial nonlocal Dirichlet energy.",
        H("Exterior potential and nonlocal energy"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("radial-complement-lower"),
                DeclarationHandle.Create(Prefix + "radial_complement_lower"),
                H("The centered interval removes the most radial mass"),
                StatementSource.FromLean(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For an antitone nonnegative extended kernel, a measurable set of length "
                    + "at most 2r has at least the exterior potential of the interval of radius r "
                    + "centered at any fixed observation point. Compare the interval missing from "
                    + "the support with the support lying outside the interval. The former has "
                    + "at least the measure and at least the kernel value of the latter. "
                    + "Add the common exterior region; no divergent integral is subtracted. "
                    + "This is the arbitrary-kernel version of the power-kernel exchange in "
                    + "Di Nezza, Palatucci and Valdinoci, Lemma 6.1, arXiv:1104.4345."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("twice-exterior-le-energy"),
                DeclarationHandle.Create(Prefix + "twice_exterior_le_energy"),
                H("Both cross sectors contribute"),
                StatementSource.FromLean(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a measurable complex source vanishing off S, the full symmetric pair "
                    + "energy dominates twice its squared mass weighted by the actual exterior "
                    + "potential. The S times its complement and complement times S contributions "
                    + "are equal by Tonelli and symmetry. The remaining interactions are nonnegative."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("radial-energy-lower"),
                DeclarationHandle.Create(Prefix + "radial_energy_lower"),
                H("A uniform energy floor from support length"),
                StatementSource.FromLean(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The exterior comparison gives the same radial tail floor at each source "
                    + "point. Integrating it in the two-sector bound yields twice the full tail "
                    + "times the squared mass as a lower bound for the full pair energy. "
                    + "All quantities are extended nonnegative integrals, so no square-integrability "
                    + "or finite-energy assumption is hidden. The radius may be zero; zero support "
                    + "measure then forces zero extended mass. A native gamma application uses a "
                    + "positive radius and separately identifies the finite positive-shift energy."))),
                DescribeRole.Theorem)),
        []));
}
