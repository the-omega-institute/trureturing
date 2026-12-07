using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class ActualXiHeightEnergyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Poisson energy of the actual shifted xi quotient at general observation height",
        H("Poisson energy at general observation height"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("shifted-xi-height-energy"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/ActualXiHeightEnergy.shifted_xi_height_energy"),
                H("Energy at general observation height"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Fourier/axler2001harmonicfunctiontheory")),
                Blocks(
                    Paragraph(Text(
                        "Let the shift ε and the observation height y be nonnegative with y + ε > 0. "
                        + "Integrate |1 − Bε(t + iy)|² against the centered Cauchy measure of scale a ≥ 0. "
                        + "The result equals 2(1 − Re Bε(i(a + y))) minus the integral of one minus the signed zero product "
                        + "against the same measure. At each distinct signed ordinate γ, the product repeats the factor "
                        + "((t − γ)² + (y − ε)²)/((t − γ)² + (y + ε)²) according to its analytic multiplicity. "
                        + "At a = 0 the centered Cauchy measure is Dirac at zero.")),
                    Paragraph(Text("The frozen theorem "),
                        Ref("D5/S3/Zeros/GRH.riemannHypothesis"),
                        Text(" places the centered zeros on the real axis and keeps the denominator "
                        + "nonzero throughout the shifted closed upper half-plane. Reflection "
                        + "matches the positive and negative zeros with equal multiplicities. "
                        + "The signed factors lie in [0, 1], so their finite products decrease "
                        + "under inclusion and converge even when a factor vanishes. "
                        + "Pairing them gives the squared modulus of the actual quotient. "
                        + "At positive scale apply the Poisson identity to the height-translated quotient. "
                        + "At zero scale the Dirac measure evaluates both integrals at zero.")),
                    Paragraph(Text(
                        "The conditions include the real boundary y = 0 with ε > 0 and "
                        + "the zero-shift case ε = 0 with y > 0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shifted-xi-height-energy-first-order"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/ActualXiHeightEnergy.shifted_xi_height_energy_first_order"),
                H("Uniform first-order energy across observation heights"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a nonnegative Cauchy scale a. For h > 0 and λ in [0, 1], "
                        + "observe at height λh and use shift (1 − λ)h. The Poisson energy of "
                        + "the shifted quotient's difference from one, divided by h, converges "
                        + "uniformly in λ as h decreases to zero.")),
                    Paragraph(Text(
                        "For the signed actual ordinates γₙ with multiplicities mₙ, "
                        + "the limit is 4π(1 − λ) times the sum of mₙPₐ(γₙ) minus the "
                        + "sum of Pₐ(γₙ) times the single-zero deficit masses at depth 4λ(1 − λ). "
                        + "The mass at multiplicity m and depth r is the real-line integral "
                        + "of 1 − (1 − r/(1 + u²))^m. At a = 0 the measure is Dirac at zero and "
                        + "P₀ vanishes identically, so the limit is zero.")),
                    Paragraph(Text("The frozen theorem "),
                        Ref("D5/S3/Zeros/GRH.riemannHypothesis"),
                        Text(" puts all nontrivial zeros on the critical line and gives nonvanishing to its right. "
                        + "The canonical zero enumeration is injective, so the signed real ordinates are distinct. "
                        + "Regroup the signed factors of the general-height "
                        + "Poisson identity by multiplicity, then apply uniform deficit localization. "
                        + "At the anchor, the two arguments of ξ differ from 1/2 + a by "
                        + "(2λ − 1)h and h. The derivative remainder is uniform on those offsets. "
                        + "The center-subtracted resolvent identifies the resulting logarithmic "
                        + "derivative with the Poisson zero mass. At zero scale the quotient expansion uses "
                        + "nonvanishing of ξ at the center (xi_center_nonzero). Reflection gives a zero first derivative there, "
                        + "and the uniform expansion controls the squared pointwise error.")),
                    Paragraph(Text(
                        "The ratio endpoints give the real boundary and the zero shift. "
                        + "At λ = 1/2, replacing h by 2ε gives the equal-height coefficient in "),
                        Ref("D5/S3/Analytic/ShiftedXiPoisson/ActualXiInteriorCoefficient.shifted_xi_interior_energy_first_order"),
                        Text(". Uniformity holds for each fixed Cauchy scale. An arithmetic Mellin norm "
                        + "comparison needs a separate estimate."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/ActualShiftedXiEnergy")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/ActualXiInteriorCoefficient")),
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
