using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZeroData.CenteredLi;

internal sealed class SpectrumEnergyDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/ZeroData/CenteredLi/SpectrumEnergy.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Conjugate-paired Cayley packets have exact diagonal square energy.",
        H("Finite and infinite squared-multiplicity energies"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("energyterm"),
                DeclarationHandle.Create(Prefix + "energyTerm"),
                H("EnergyTerm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a positive-ordinate spectrum S and index j, e(S,j) is twice m(j) squared divided by D(gamma(j)). The factor two retains both conjugate ordinate signs."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("bandenergy"),
                DeclarationHandle.Create(Prefix + "bandEnergy"),
                H("BandEnergy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S and real T,V, the band energy is the finite sum of e(S,j) over the cutoff at V with the cutoff at T removed. When T<=V this is the height band T<gamma(j)<=V."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("tailenergy"),
                DeclarationHandle.Create(Prefix + "tailEnergy"),
                H("TailEnergy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S and real T, the tail energy is the real series whose jth term is e(S,j) if T<gamma(j), and zero otherwise. Its definition is unconditional; limit identifications below assume summability."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signedfrequency"),
                DeclarationHandle.Create(Prefix + "signedFrequency"),
                H("SignedFrequency"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S, index j and Boolean sign b, the signed frequency is q(gamma(j)) when b is true, and its complex conjugate when b is false."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("signedcoefficient"),
                DeclarationHandle.Create(Prefix + "signedCoefficient"),
                H("SignedCoefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a spectrum S, index j and Boolean sign b, the signed coefficient is m(j)a(gamma(j)) when b is true, and its complex conjugate when b is false."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("energyterm-nonneg"),
                DeclarationHandle.Create(Prefix + "energyTerm_nonneg"),
                H("EnergyTerm nonneg"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Every diagonal energy term e(S,j) is nonnegative for every positive-ordinate spectrum and index."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("tailenergy-nonneg"),
                DeclarationHandle.Create(Prefix + "tailEnergy_nonneg"),
                H("TailEnergy nonneg"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The real tail-energy series is nonnegative for every spectrum and real cutoff."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q-injective"),
                DeclarationHandle.Create(Prefix + "q_injective"),
                H("Q injective"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The complex Cayley frequency is injective as a function of the real height."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("q-im-pos"),
                DeclarationHandle.Create(Prefix + "q_im_pos"),
                H("Q im pos"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every positive real height t, the imaginary part of q(t) is strictly positive."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("norm-signedfrequency"),
                DeclarationHandle.Create(Prefix + "norm_signedFrequency"),
                H("Norm signedFrequency"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every positive-ordinate spectrum, index and Boolean sign, the signed Cayley frequency has unit norm."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signedfrequency-injective"),
                DeclarationHandle.Create(Prefix + "signedFrequency_injective"),
                H("SignedFrequency injective"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every positive-ordinate spectrum S, its signed Cayley frequency is injective on pairs of an index and a Boolean sign. Positive ordinates place the two signs in disjoint open semicircles."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-packet-pair"),
                DeclarationHandle.Create(Prefix + "signed_packet_pair"),
                H("Signed packet pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S, index j and natural n, summing the two signed coefficient-frequency terms gives the complex embedding of m(j)K(n,gamma(j))."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-packet-sum"),
                DeclarationHandle.Create(Prefix + "signed_packet_sum"),
                H("Signed packet sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S, finite index set s and natural n, the signed exponential packet summed over s and both signs equals the complex embedding of the real paired kernel packet over s."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-coefficient-pair-energy"),
                DeclarationHandle.Create(Prefix + "signed_coefficient_pair_energy"),
                H("Signed coefficient pair energy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and index j, the sum of the squared coefficient norms for both Boolean signs equals e(S,j)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("signed-coefficient-energy"),
                DeclarationHandle.Create(Prefix + "signed_coefficient_energy"),
                H("Signed coefficient energy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and finite index set s, the total squared norm of the two signed coefficients per index equals the sum of e(S,j) over s."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spectrum-cut-mono"),
                DeclarationHandle.Create(Prefix + "spectrum_cut_mono"),
                H("Spectrum cut mono"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and real T<=V, its cutoff at T is contained in its cutoff at V."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("packet-sub-eq-band"),
                DeclarationHandle.Create(Prefix + "packet_sub_eq_band"),
                H("Packet sub eq band"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S, natural n and real T<=V, the difference p(V,n)-p(T,n) is the kernel packet on the height band T<gamma(j)<=V."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-packet-difference-meansquare-tendsto"),
                DeclarationHandle.Create(Prefix + "finite_packet_difference_meanSquare_tendsto"),
                H("Finite packet difference meanSquare tendsto"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and real T<=V, the discrete square mean of p(V)-p(T) tends to the finite band energy as the natural sample size tends to infinity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-packet-difference-meannorm-tendsto"),
                DeclarationHandle.Create(Prefix + "finite_packet_difference_meanNorm_tendsto"),
                H("Finite packet difference meanNorm tendsto"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and real T<=V, the root mean square of p(V)-p(T) tends to the square root of its finite band energy."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("bandenergy-eq-sum-tail"),
                DeclarationHandle.Create(Prefix + "bandEnergy_eq_sum_tail"),
                H("BandEnergy eq sum tail"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S and real T,V, the band energy equals the sum over the cutoff at V of e(S,j) when gamma(j)>T, and zero otherwise."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spectrum-cut-tendsto"),
                DeclarationHandle.Create(Prefix + "spectrum_cut_tendsto"),
                H("Spectrum cut tendsto"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S, its finite inclusive cutoff sets tend to the complete index set as the real cutoff tends to infinity."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("bandenergy-tendsto-tailenergy"),
                DeclarationHandle.Create(Prefix + "bandEnergy_tendsto_tailEnergy"),
                H("BandEnergy tendsto tailEnergy"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For every spectrum S whose energy terms are summable and every fixed real T, the finite band energy between T and V tends to the strict-tail energy above T as V tends to infinity."))),
                DescribeRole.Theorem))));
}
