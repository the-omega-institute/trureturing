using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.FiniteMode;

internal sealed class DiscreteSpectralHeatDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Discrete Spectral Heat Certificates",
        H("Discrete Spectral Heat Certificates"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("total-energy-certificate"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/TwistedGround/FiniteMode/DiscreteSpectralHeat.total_energy_certificate"),
                H("Total energy 4 with complementary gap 7"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let b be nonnegative and let c(k) be a nonnegative summable sequence of spectral masses. The integer energy label is E=3 H_tot. Put A_n=b*2^(-4n)+sum_k c(k)*2^(-(7+k)n) and B_n=2^(4n)*A_n. The theorem derives the exact identity B_n=b+sum_k c(k)*2^(-(3+k)n), then proves max(0,(8 B_(n+1)-B_n)/7) <= b <= B_(n+1). The interval width is at most (B_n-B_(n+1))/7, and the upper error is at most 8^(-(n+1))*sum_k c(k). Both endpoints converge to b. The raw finite energy cutoffs converge to A_n for every fixed n; no finite support assumption is used.")),
                    Paragraph(Text("The proof uses Mathlib summable comparison, ordered infinite sums and geometric convergence. It derives contraction term by term from the exact dyadic multipliers. This is the source-target coefficient estimate of the registered original-cap heat problem, rather than a new spectral theorem or a literature novelty claim. Its source is the original cap heat target in trureturing-requests issue 1669, comment 7497782009.")),
                    Paragraph(Text("For a Hilbert vector y on the original balanced four-seam cut, the intended substitution is b=norm(R4 y)^2 and c(k)=the mass of the D-projected vector at E=7+k, where D=Q_(1,1)+Q_(2,2). Applying this theorem to that vector still requires a proved discrete spectral resolution, summability and the stated sector gap. Those physical representation premises are not formalized here. The old H30 opposite and K23 ordinary incidences, all four seams, the charge rectifier, spectator, and distinct E and T preparations remain part of that external realization. No marked cap chart, numerical original mass, cap transport or AdS/CFT conclusion follows from this scalar theorem alone."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-shell-certificate"),
                DeclarationHandle.Create("D5/S3/VertexAlgebra/TwistedGround/FiniteMode/DiscreteSpectralHeat.physical_shell_certificate"),
                H("Exact cancellation of physical energy 2 and detection of energy 3"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("In the physical sector let d be the energy-2 mass, b the energy-3 mass, and c(k) nonnegative summable masses at energies 4+k. The normalized bounded moment is f_n=d+b*2^(-n)+sum_k c(k)*2^(-(k+2)n). Define J_n=2^(n+1)*(f_n-f_(n+1)). The theorem derives J_n=b+sum_k [2*(1-2^(-(k+2)))*c(k)]*2^(-(k+1)n). Thus d cancels exactly, the energy-3 coefficient is fixed to one, and every higher-energy multiplier contracts with ratio at most one half. It proves max(0,2 J_(n+1)-J_n) <= b <= J_(n+1), width at most J_n-J_(n+1), and upper error at most 2*2^(-(n+1))*sum_k c(k). Both endpoints converge to b, and arbitrary finite cutoffs converge to f_n. The estimate applies for every natural n to the sector-restricted moment; the original full-space heat measurements use n at least one.")),
                    Paragraph(Text("The raw heat F_n=d*2^(-2n)+b*2^(-3n)+sum_k c(k)*2^(-(4+k)n) is connected exactly by f_n=4^n F_n. In particular the theorem checks 2 J_2-J_1=16*(-F_1+20 F_2-64 F_3), giving the original three-heat-moment polynomial with all coefficients and scales fixed. Cancellation holds for every real d, so a sign assumption on the energy-2 coefficient is unnecessary for the algebraic certificate.")),
                    Paragraph(Text("The intended normalized operator is S=4 Pi_(sigma,0) 2^(-H_p). The physical energies 2,3,4,... give the displayed eigenvalues; H_p=3 is the entire signed excitation-5/3 shell, including all multiplicities and arbitrary complementary factors. This scalar theorem does not identify Pi with the marked chart, prove the original Hilbert spectral decomposition, or compute its coefficients. Quadratic-form application to each linear combination of E and T outputs would yield cross Gram bounds after those representation premises are supplied. No matrix-order or cap-realization theorem is asserted here."))),
                DescribeRole.Theorem))));
}
