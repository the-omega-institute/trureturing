using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class ActualXiInteriorCoefficientDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Interior Poisson energy of the actual shifted xi quotient",
        H("The actual zero coefficient"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("shifted-xi-interior-energy-first-order"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/ActualXiInteriorCoefficient.shifted_xi_interior_energy_first_order"),
                H("Interior Poisson energy asymptotics"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ξ be the entire completed zeta function and let Bε(z) be the quotient " +
                        "ξ(1/2−ε−iz) / ξ(1/2+ε−iz). Fix a nonnegative Poisson width a. For a > 0, use the centered Cauchy density " +
                        "Pₐ(t) = a / (π(t²+a²)). At a = 0, use the Dirac measure at zero and P₀(t) = 0. The distinct actual nontrivial zeros " +
                        "have signed ordinates γₙ and analytic multiplicities mₙ. Set " +
                        "b(m) = binom(2m,m) / 4^m.")),
                    Paragraph(Text(
                        "As ε decreases to zero through positive values, the integral of " +
                        "|1−Bε(t+iε)|² against this Cauchy measure, divided by ε, tends to " +
                        "4π times the sum of mₙ(1−b(mₙ))Pₐ(γₙ). Both signs of the ordinates " +
                        "are included and the series converges.")),
                    Paragraph(Text(
                        "For positive width, D5.S3.Zeros.GRH.riemannHypothesis and distinct zero enumeration give distinct " +
                        "real ordinates. The weighted reciprocal-square estimate gives summability " +
                        "of the Poisson masses. Group the actual product over finite multiplicity " +
                        "fibers and apply first-order Poisson localization at scale 2ε and depth one. " +
                        "SingleZeroDeficit.endpoint_deficit_mass gives the multiplicity-m mass 2πm b(m).")),
                    Paragraph(Text(
                        "At the Poisson anchor i(a+ε), the shifted quotient becomes ξ(1/2+a) divided by " +
                        "ξ(1/2+a+2ε). The critical-line theorem ensures nonvanishing in the open right half-plane of the critical line. Its linearized anchor contribution is four times the " +
                        "real logarithmic derivative at 1/2+a. Subtracting the normalized " +
                        "zero-resolvent formula at 1/2, where reflection gives a zero logarithmic " +
                        "derivative, identifies that real derivative with π times the sum of " +
                        "mₙPₐ(γₙ). The interior Poisson identity subtracts the product contribution, " +
                        "giving the stated coefficient.")),
                    Paragraph(Text(
                        "At zero width the theorem below gives fourth-order decay, which yields a zero first-order coefficient. The result retains " +
                        "analytic multiplicities and covers the centered Cauchy measure at depth one. The continuous-weight extension and the norm comparison with the arithmetic Mellin " +
                        "approximant require further estimates."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shifted-xi-interior-energy-dirac-fourth-order"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/ActualXiInteriorCoefficient.shifted_xi_interior_energy_dirac_fourth_order"),
                H("Fourth-order energy at zero Cauchy scale"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At zero Cauchy scale the measure is Dirac at zero. The energy is " +
                        "|1−Bε(iε)|². Dividing by ε⁴ and letting real nonzero ε tend to zero " +
                        "gives sixteen times the square " +
                        "of the sum of mₙ/γₙ² over the positive ordinates.")),
                    Paragraph(Text(
                        "Let F be the normalized entire xi function in the squared coordinate. " +
                        "The anchor quotient is 1/F(−4ε²) and F(0)=1. Differentiating " +
                        "1−1/F at zero identifies the coefficient of ε² before taking the " +
                        "squared norm. Differentiation of the locally uniform product at zero " +
                        "identifies F′(0) with the negative of the positive-ordinate reciprocal-square " +
                        "mass. The critical-line theorem makes the squared ordinates real, and " +
                        "the summation retains the analytic multiplicities."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitFirstOrder")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/SingleZeroDeficit")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Zeros/Resolvent/XiSquareExteriorRemainder")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Zeros/Resolvent/ActualXiDictionary")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Zeros/Resolvent/XiNormalizedResolvent")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Zeros/GRH"))
        ]));
}
