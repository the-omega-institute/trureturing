using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class HalfPlanePoissonEnergyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Boundary energy under the upper half-plane Poisson measure",
        H("Upper half-plane Poisson energy"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("half-plane-poisson-energy"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/HalfPlanePoissonEnergy.cauchy_poisson_energy"),
                H("The boundary squared distance to one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Analytic/axler2001harmonicfunctiontheory")),
                Blocks(
                    Paragraph(Text(
                        "Let a be positive. Suppose f is holomorphic in the upper half-plane, "
                        + "continuous on its closure and bounded there by one in modulus. "
                        + "Against the centered Cauchy probability measure of scale a, the "
                        + "boundary integral of |1 − f(t)|² equals 2(1 − Re f(ia)) minus "
                        + "the boundary integral of 1 − |f(t)|².")),
                    Paragraph(Text(
                        "For radii below one, the disk mean value formula computes the mean "
                        + "of f composed with the Cayley map. The normalized circle Haar "
                        + "measure pulls back to the Cauchy measure with density "
                        + "a / (π(t² + a²)). Bounded convergence sends the radii to one, "
                        + "and reflection preserves this measure. Expanding the squared "
                        + "distance then gives the stated identity.")),
                    Paragraph(Text(
                        "Axler, Bourdon and Ramey, Harmonic Function Theory, second edition, "
                        + "Theorem 7.5, p. 148, gives the Poisson representation for bounded "
                        + "continuous harmonic functions on the closed half-space. "
                        + "In Quantum Geometry, appendix M, unit-modulus boundary values "
                        + "remove the last integral. Applying the formula to a completed "
                        + "zeta quotient requires its own analytic and boundary estimates."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/Characterizations/ShiftedHerglotzCriterion")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Weil/TestFunctions/WhiteToHaarIdentity")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Weil/Budget/FullCirclePrimalAttainment"))
        ]));
}
