using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.TwistedGround.FiniteMode;

internal sealed class BoundedStressSamplesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/VertexAlgebra/TwistedGround/FiniteMode/BoundedStressSamples.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Shared Bounded Mixed Stress Samples",
        H("Shared Bounded Mixed Stress Samples"),
        Blocks(
            Paragraph(Text("Let J be a positive natural number. The common table has indices (i,j,k,sigma,tau) in (Z/JZ)^3 times two Boolean signs. A true sign denotes the positive flow time and a false sign the negative time. The standard character is chi(j)=exp(2*pi*i*j/J). For real q, define a_e(j)=q^(-e) chi(-je)/J, with integer negative powers, and d_s(sigma)=sigma/(2*i*s). The readout weight is a_4(i) d_s(sigma) a_e(j) d_t(tau) a_4(k). Thus the selecting characters have negative sign and the ordered flow factors retain their literal order.")),
            Describe.Lean(
                DescribeId.Create("filter-coefficient-budget"),
                DeclarationHandle.Create(Module + "filter_weight_budget"),
                H("One-filter absolute coefficient budget"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every real q>0, every positive natural J and every natural e, the sum over j in Z/JZ of norm(a_e(j)) is exactly q^(-e). This coefficient statement does not require e<J or q<1; those additional conditions belong to the contraction and alias estimates of the Hilbert filter."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shared-sample-count"),
                DeclarationHandle.Create(Module + "sample_count"),
                H("A single shared table of 4 J cubed samples"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every positive natural J, the common index type has cardinality exactly 4*J^3. Its three cyclic indices are canonically equivalent to indices in Fin J. This count is independent of the chosen middle energy e and therefore applies to one table shared by all three outputs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-absolute-budget"),
                DeclarationHandle.Create(Module + "sample_weight_budget"),
                H("Exact absolute weight of the ordered two-stress readout"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every q>0, positive natural J, natural e and positive real s,t, the sum of the absolute readout weights over the common table is exactly q^(-(8+e))/(s*t). Each weight has norm q^(-(8+e))/(4*s*t*J^3). At e=4+3*n this is q^(-(12+3*n))/(s*t). The coefficient accounting includes all three deheated filters and both centered differences."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("bounded-readout-operator"),
                DeclarationHandle.Create(Module + "sample_readout_l_norm"),
                H("Bounded linear readout on a Banach-valued table"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every complex normed vector space E, q>0, positive natural J, natural e and positive real s,t, the weighted readout is a continuous complex-linear map from tables with the supremum norm into E. Its operator norm is at most q^(-(8+e))/(s*t). Completeness of E is unnecessary."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("shared-table-noise"),
                DeclarationHandle.Create(Module + "sample_readout_noise"),
                H("Propagation of a certified error at every table entry"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every complex normed vector space E, q>0, positive natural J, natural e, positive real s,t, two E-valued tables V,Vprime and real eta, if norm(V(p)-Vprime(p)) is at most eta for every shared index p, the norm of the difference of their shell-e readouts is at most eta*q^(-(8+e))/(s*t). The proof subtracts the weighted sums and bounds every term with the same pointwise certificate. The statement supports scalar entry errors and matrix operator errors as separate choices of E; it does not identify their error parameters."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-shared-noise-certificates"),
                DeclarationHandle.Create(Module + "three_readouts_noise"),
                H("The modes two, three and four from one table"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the same q,J,s,t,E,V,Vprime,eta hypotheses and per-node error certificate, let r range over Fin 3, put n=r+2 and e=4+3*n, and read the same table with the shell-dependent middle character. Simultaneously for every r, the difference of these readouts has norm at most eta*q^(-(12+3*n))/(s*t). These are n=2,3,4 and middle shells 10,13,16; the two outer shells remain 4. The fourth mode is included with exactly the same measurement table."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ordered-finite-expansion"),
                DeclarationHandle.Create(Module + "ordered_expansion"),
                H("The actual noncommuting ordered product expands into the shared table"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every complex algebra A whose underlying operations form a ring, every real q,s,t, positive natural J, natural e, collar family C indexed by Z/JZ and Boolean-indexed flow pairs W,U, define F_e=sum_j a_e(j) C_j. The literal product F_4 centered(s,W) F_e centered(t,U) F_4 equals the sum of the stated readout weights times C_i W_sigma C_j U_tau C_k over the shared table. The proof uses finite distributivity and central scalar multiplication; no collar or flow operators are commuted. For bounded Hilbert operators, subsequent compression on the two original output columns is linear and therefore preserves this expansion.")),
                    Paragraph(Text("These finite algebra and noise results neither construct the independently reflected Q134 flow nor evaluate the original attachment. An applied certificate still requires the original two attached columns, their norms, the marked complex collars, native mode normalization, the reflected flow and its column moment bounds, and measured ordered table entries with their stated error norm. The full spectator, all four joins P123,Q243,P142,Q134, and H30 opposite/right with K23 ordinary/left at Q134 must be retained by that supplied realization. No reference cap, factorization, Gram inverse or numerical original amplitude is asserted here."))),
                DescribeRole.Theorem))));
}
