using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class JointKernelHexagonDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A joint hexagon obstruction for three sector kernel lines",
        H("A joint hexagon obstruction for three sector kernel lines"), Blocks(
            Describe.Lean(DescribeId.Create("mub-kernel-edge-hexagon-support"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/JointKernelHexagon.edge_hexagon_support"),
                H("One zero-sum edge has a hexagon support bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three literal raw dots on one edge sum to zero. Their common absolute cap bounds each weighted edge evaluation by the cap times the difference between the largest and smallest weight. For a nonnegative cap, assigning the two extreme weights opposite saturated dots and the remaining weight a zero attains this bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-kernel-dual-row-contraction"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/JointKernelHexagon.weighted_kernel_equation"),
                H("The four original site kernel equations give the literal edge weights"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A freely chosen real dual vector is contracted with the four kernel equations of a unit-diagonal symmetric site Gram. Every edge coefficient is the sum of the two cross products of a kernel coordinate and a dual coordinate. This formula does not introduce joint diagonalization, nearly flat frame assumptions or a surrogate cross Gram."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-kernel-six-edge-support"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/JointKernelHexagon.actual_heron_kernel_dual_bound"),
                H("The six edges give one joint certificate across all sectors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three inputs are real symmetric four-by-four matrices with unit diagonals and supplied kernel vectors. Each unordered pair of sites has a triple of off-diagonal entries summing to zero and satisfying both signed Heron inequalities. Summing the edge support bounds gives a necessary dual inequality for any three dual rows."))), DescribeRole.Theorem),
            SharpHexagon(), LinearRelaxation(), DenseCertificate(), Scope())));

    private static DocumentBlock SharpHexagon() => new DocumentBlock.Section(
        H("The sharp convex hull on one site edge"), Blocks(
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) derived the joint screen and dense frame in original #42144, registered in #39201 comment 7550248143. " +
                "The jointly necessary raw-matrix inequality is integrated in #45640. " +
                "[Original Lean](https://github.com/the-omega-institute/trureturing/blob/8374b5e99d96543577ddc91869e79fa916909886/D5/S3/Quantum/FourierCircuit/JointKernelHexagon.lean) · " +
                "[Original exposition](https://github.com/the-omega-institute/trureturing/blob/8374b5e99d96543577ddc91869e79fa916909886/Blueprint/D5/S3/Quantum/FourierCircuit/JointKernelHexagon.scribe.cs) · " +
                "[Original registration](https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7550248143).")),
            Paragraph(Text("Put R = √(2√3−3), which is positive since 4·3 > 9. At an original site edge write its three real sector dots as (a,b,c) " +
                "and E = a²+b²+c². PairHeron requires a+b+c = 0 and 12−12E−E² ± 48abc ≥ 0 for both signs. " +
                "The pinned sharp_Heron theorem gives (a²+3)² ≤ 12. As a²+3 is positive, taking the nonnegative square root yields " +
                "a² ≤ 2√3−3 = R², hence |a| ≤ R. Rotating PairHeron gives the same bound for b and c. Thus the raw triple lies in " +
                "Kᵣ = {(a,b,c) ∈ [−R,R]³ : a+b+c = 0}. " +
                "[Paired Heron definition](https://github.com/the-omega-institute/trureturing/blob/4a6cc8d449d1000c10777cee3d14665992541dc7/D5/S3/Quantum/FourierCircuit/PairedHeronKernelParity.lean#L23-L26) · " +
                "[Rotation of PairHeron](https://github.com/the-omega-institute/trureturing/blob/4a6cc8d449d1000c10777cee3d14665992541dc7/D5/S3/Quantum/FourierCircuit/PairedHeronKernelParity.lean#L117-L118) · " +
                "[Sharp coordinate inequality](https://github.com/the-omega-institute/trureturing/blob/eb9208984f7bf27597a4a3d4e123951283ee38e6/D5/S3/Quantum/FourierCircuit/NearHadamardBell.lean#L72-L96).")),
            Paragraph(Text("An extreme point of this plane section must saturate at least two coordinates. Otherwise two unsaturated coordinates " +
                "can be perturbed by small opposite increments in either direction, expressing the point as a nontrivial midpoint. The saturated " +
                "coordinates must have opposite signs, as equal signs would force the third to have magnitude 2R. Each resulting point is extreme " +
                "because the two saturated coordinates fix it on the plane. Therefore the compact polygon is the convex hull of the six permutations " +
                "of (R,0,−R). At any of these vertices E = 2R², abc = 0 and 12−12E−E² = 4(12−(R²+3)²) = 0. " +
                "All six vertices are paired-Heron triples, so Kᵣ is exactly the convex hull of the original edge region. " +
                "[Original vertex identity](https://github.com/the-omega-institute/trureturing/blob/8374b5e99d96543577ddc91869e79fa916909886/D5/S3/Quantum/FourierCircuit/JointKernelHexagon.lean#L88-L92).")),
            Paragraph(Text("The support value in direction (p,q,h) is exactly R(max(p,q,h)−min(p,q,h)). The theorem edge_hexagon_support gives " +
                "the upper bound. Put +R at an index of maximum weight, −R at a distinct index of minimum weight, and 0 at the third. " +
                "This attains the bound in Kᵣ and in the original edge region. Ties permit any consistent choice, including distinct indices " +
                "when the weights are all equal. The same support argument holds for any radius R ≥ 0. " +
                "[Edge support](https://github.com/the-omega-institute/trureturing/blob/eb9208984f7bf27597a4a3d4e123951283ee38e6/D5/S3/Quantum/FourierCircuit/JointKernelHexagon.lean#L20-L61)."))));

    private static DocumentBlock LinearRelaxation() => new DocumentBlock.Section(
        H("Dual completeness for the joint linear edge relaxation"), Blocks(
            Paragraph(Text("Fix kernel directions k₀,k₁,k₂ in the original site coordinates. Orthogonality is allowed and the linear argument works " +
                "for arbitrary fixed rows. Use edge order (01,02,03,12,13,23). For edge e = (i,j) write the three unknown raw dots as vₘ,e, " +
                "m = 0,1,2. Let Aₘ(v) be the symmetric matrix with zero diagonal and those six off-diagonals for sector m. " +
                "The candidate Gram is I₄+Aₘ(v), and its literal kernel equation is Aₘ(v)kₘ = −kₘ. For arbitrary dual rows wₘ ∈ ℝ⁴, " +
                "the coefficient at edge e in this contraction is dₘ,e = wₘ,ᵢ kₘ,ⱼ + wₘ,ⱼ kₘ,ᵢ, exactly dualEdge. " +
                "This is weighted_kernel_equation in the original site coordinates. " +
                "[Kernel contraction and six-edge bound](https://github.com/the-omega-institute/trureturing/blob/eb9208984f7bf27597a4a3d4e123951283ee38e6/D5/S3/Quantum/FourierCircuit/JointKernelHexagon.lean#L63-L138).")),
            Paragraph(Text("In the relaxation, take v in the product Kᵣ⁶ and let L(v) = (A₀(v)k₀,A₁(v)k₁,A₂(v)k₂) ∈ (ℝ⁴)³. " +
                "This compact convex domain has a nonempty compact convex image under L. For every w = (w₀,w₁,w₂), " +
                "independent maximization on the six edges gives the exact support of L(Kᵣ⁶) as R times the sum of the six ranges " +
                "maxₘ dₘ,e − minₘ dₘ,e. The edge maximizers can be chosen independently, so the sum is attained.")),
            Paragraph(Text("Feasibility of all three linear kernel equations is membership of b = (−k₀,−k₁,−k₂) in L(Kᵣ⁶). " +
                "Membership implies the dual inequality −∑ₘ wₘ·kₘ ≤ R ∑ₑ(maxₘ dₘ,e − minₘ dₘ,e) for every w. " +
                "For the converse, if b is outside the image, choose a closest point p in the image by compactness. " +
                "Convexity and the one-sided derivative of squared distance along each segment from p to y in the image give " +
                "(b−p)·(y−p) ≤ 0. Hence w = b−p strictly separates b from the image, since w·b = w·p+‖w‖² > w·p ≥ w·y. " +
                "That w violates the displayed inequality. This proves the iff for the joint linear convex edge relaxation.")),
            Paragraph(Text("The current joint_kernel_dual_bound gives necessity for any supplied common edge cap and the three literal kernel equations. " +
                "The frozen actual_heron_kernel_dual_bound binds real symmetric unit-diagonal matrices with supplied kernels and Paired Heron on all six raw edges. " +
                "Its stated constant is 11/16. The sharp radius and separation argument above give a written application at R. " +
                "Passing the resulting dual tests certifies feasibility only in the linear relaxation. The original nonlinear Heron conditions, " +
                "PSD and rank of the assembled matrices, and physical realizability are additional requirements. " +
                "[Actual-matrix necessary theorem](https://github.com/the-omega-institute/trureturing/blob/eb9208984f7bf27597a4a3d4e123951283ee38e6/D5/S3/Quantum/FourierCircuit/JointKernelHexagon.lean#L125-L161)."))));

    private static DocumentBlock DenseCertificate() => new DocumentBlock.Section(
        H("Three separate positive Gram completions fail jointly"), Blocks(
            Paragraph(Text("Use Zhang's dense integer kernel rows k₀ = (95,38,−76,−114), k₁ = (94,106,40,87), k₂ = (92,−100,101,−24). " +
                "Adjoin (−54,81,108,−90). The row Gram of these four rows is 29241 I₄, so dividing each row by 171 gives a real rational orthogonal frame. " +
                "All rows have full support. The first normalized row has absolute entry 38/171, whose distance from 1/2 exceeds 1/800, " +
                "so the frame lies outside the near-Hadamard chart even under row or column sign changes and permutations. " +
                "[Original dense orthogonal kernel gap](https://github.com/the-omega-institute/trureturing/blob/8374b5e99d96543577ddc91869e79fa916909886/D5/S3/Quantum/FourierCircuit/JointKernelHexagon.lean#L94-L124).")),
            Paragraph(Text("The following independently constructed completions certify separate feasibility. In edge order (01,02,03,12,13,23), " +
                "put the listed values symmetrically above and below the diagonal and set each diagonal entry to 1. " +
                "For k₀ take (−6,6,14,−9,9,−14)/24. For k₁ take (−2175,−174,−1030,−522,−1650,−776)/3480. " +
                "For k₂ take (12672,−21888,8912,24120,−17119,−15532)/40128. These are new certificates for the same three kernel lines. " +
                "Zhang's original completion coordinates are unavailable in the four source files.")),
            Paragraph(Text("Multiplication gives Gₘkₘ = (0,0,0,0) in each case. The leading principal minors of orders 1,2,3 are " +
                "(1,15/16,25/32), (1,39/64,23/40), and (1,325/361,8741/254144), respectively. " +
                "The maximum absolute raw dots are 7/12, 5/8 and 1005/1672, each at most 2/3. For the leading 3×3 block A, " +
                "the positive minors give positive definiteness by Sylvester's criterion. Write G = [[A,c],[cᵀ,1]] and k = (u,v). " +
                "Here v ≠ 0 for each row. The upper equations give u = −v A⁻¹c, and the last equation then gives 1−cᵀA⁻¹c = 0. " +
                "The Schur complement congruence gives diag(A,0), so each G is PSD of rank exactly three and its kernel is precisely the specified line. " +
                "Each is a real Gram of four unit vectors in three dimensions.")),
            Paragraph(Text("For the joint test use Zhang's dual rows (−3,2,−29,64), (−17,20,−20,4) and (−19,−19,−7,−17). " +
                "The three coefficient rows are (76,−2527,6422,−1254,2204,−1558), (78,−2560,−1103,−1320,2164,−1580) " +
                "and (152,−2563,−1108,−1219,2156,−1549). Thus the six ranges are (76,36,7530,101,48,31) and sum to 7822. " +
                "The left side is 5378, greater than even the upper bound (11/16)·7822 = 43021/8. The gap is 3/8 in integer normalization " +
                "and 1/456 after dividing all kernel rows by 171. Since R < 11/16, the same strict obstruction excludes joint feasibility at R, " +
                "even with just the linear kernel equations and zero-sum edges subject to the common cap. The separate PSD completions therefore " +
                "cannot witness joint admissibility of these lines."))));

    private static DocumentBlock Scope() => new DocumentBlock.Section(
        H("Formal and physical scope"), Blocks(
            Paragraph(Text("Zhang's opposite_zero_vertex, dense_orthogonal_kernel_gap and kernel_columns_orthogonal are native Lean declarations " +
                "in the frozen source at the pinned original #42144 head. The written vertex polynomial and the finite frame's dot products " +
                "recover the vertex identity and the three pairwise orthogonality equalities. The written dense contradiction uses the current " +
                "joint_kernel_dual_bound with the original KillsFamily equations and Edge (11/16) on all six edges. " +
                "[Original vertex identity](https://github.com/the-omega-institute/trureturing/blob/8374b5e99d96543577ddc91869e79fa916909886/D5/S3/Quantum/FourierCircuit/JointKernelHexagon.lean#L90-L92) · " +
                "[Original dense gap and orthogonality](https://github.com/the-omega-institute/trureturing/blob/8374b5e99d96543577ddc91869e79fa916909886/D5/S3/Quantum/FourierCircuit/JointKernelHexagon.lean#L100-L124) · " +
                "[Current dual necessity](https://github.com/the-omega-institute/trureturing/blob/eb9208984f7bf27597a4a3d4e123951283ee38e6/D5/S3/Quantum/FourierCircuit/JointKernelHexagon.lean#L125-L138).")),
            Paragraph(Text("The exact-radius hull and dual sufficiency have written proofs. The written Schur complement argument proves PSD and rank three " +
                "for each displayed matrix. Exact rational LDLᵀ factorizations also verify those two conclusions for the three explicit completions. " +
                "Retained Lean correspondence for the sharp hull, separation converse and completion assembly remains open. Zhang reported 4,913 rational support controls and exact checks of three PSD matrices. " +
                "The historical replay data and code are unavailable in the original four files. The new completions establish separate real Gram " +
                "feasibility, while joint physical common-C3 realization and unrestricted MUB6 remain open.")),
            Paragraph(Text("The existing #45640 Reg disclosure remains open for edge_hexagon_support, weighted_kernel_equation, joint_dual_bound, " +
                "joint_kernel_dual_bound and actual_heron_kernel_dual_bound. The convex sufficiency and completion correspondence have no validated Reg registration. " +
                "[Registration advisories](https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7860015318)."))));
}
