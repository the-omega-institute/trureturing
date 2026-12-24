using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;

internal sealed class LiteralSectorBellCapDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual spinor complement and its rank-two Bell cap",
        H("The actual spinor complement and its rank-two Bell cap"), Blocks(
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) derived the literal complement and Bell cap. " +
                "Source https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7505589044")),
            Describe.Lean(DescribeId.Create("mub-literal-sector-complement"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_as_tensor"),
                H("The scaled spinor complement is a scalar identity plus the Pauli tensor sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose any finite number n of independently unit-normalized pairs of complex qubit spinors. " +
                    "Use ordered product coordinates and the determinant-one mate J(u) = (−conj(u₁), conj(u₀)). " +
                    "The crossed outer products use u ⊗ J(v) and J(u) ⊗ v. " +
                    "The Pauli convention has upper-right entry x − iy and lower-left entry x + iy, " +
                    "with y = 2 Im(conj(u₀)u₁) for the Bloch vector. " +
                    "For each pair the single-site terms cancel. Subtracting one third of the sum of the crossed terms " +
                    "from identity gives Q. Let T be the sum of the Pauli tensor products built from those same spinors. " +
                    "Each pair contributes one identity term to the cancellation, so 6Q = (6 − n)I + T. " +
                    "For the original four pairs this is 6Q = 2I + T."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mub-literal-sector-two-mode-cap"),
                DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/LiteralSectorBellCap.actual_complement_two_mode_cap"),
                H("The absolute-value cap characterizes positivity of the four-pair complement"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For four normalized pairs, supply two real unit orthogonal axes on each site " +
                    "and an exact two-mode expression for the actual tensor with real coefficients a and b. " +
                    "Reverse the left axis of each negative coefficient independently to express the same modes " +
                    "with coefficients |a| and |b|. The resulting Pauli tensors P and R are Hermitian involutions. " +
                    "Anticommutation on each site makes them commute, and the traces of P, R and PR vanish. " +
                    "Thus (I − P)(I − R) has trace four and a nonzero column that is a common −1 eigenvector. " +
                    "Testing positivity of 6Q along that column gives |a| + |b| ≤ 2. Conversely, each I + S " +
                    "for S equal to P or R is positive semidefinite because (I + S)ᴴ(I + S) = 2(I + S). " +
                    "At the cap, the identity term (2 − |a| − |b|)I and the two terms |a|(I + P) and |b|(I + R) " +
                    "have nonnegative weights. Their sum is 6Q, so Q is positive semidefinite. " +
                    "This includes zero coefficients and equality. Positivity implies the original signed cap a + b ≤ 2. " +
                    "When the supplied coefficients are the actual nonnegative singular values, positivity caps their sum."))),
                DescribeRole.Theorem),
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) derived the signed planar decomposition and the paired Gram cap. " +
                "[Original submission](https://github.com/the-omega-institute/trureturing/pull/41702), " +
                "[original registration](https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7510368084), " +
                "[source commit](https://github.com/the-omega-institute/trureturing/commit/9b91e97fa4cd1de7e9f455ca3e36fd027de0a396), " +
                "[deposited head](https://github.com/the-omega-institute/trureturing/commit/2c604bef6e9ee03423d40eb6e3494b7c7fb71ac3), " +
                "[controller continuation](https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7860831889).")),
            Paragraph(Text("For arbitrary real a, b, c, d, let M = [[a,b],[c,d]], " +
                "A = ((a+d)+i(c−b))/2 and B = ((a−d)+i(c+b))/2. Substituting z = x+iy into " +
                "f(z) = Az + B conj(z) gives (ax+by) + i(cx+dy), so M acts on the real and imaginary coordinates. " +
                "Choose unit phases α, β with A = α|A| and B = β|B|, taking the phase 1 for each zero amplitude. " +
                "The private lemma independent_phases in the frozen module D5/S3/Quantum/BlockNorm/BilinearRectangle " +
                "gives unit ξ, η with ξη = u₀ and conj(η)ξ = v₀ for any unit inputs u₀, v₀. " +
                "At u₀ = conj(α) and v₀ = conj(β), write l = ξ and r = η. Then lαr = lβ conj(r) = 1, " +
                "so l f(rz) = |A|z + |B| conj(z) = sx + ity, where s = |A|+|B| and t = |A|−|B|. " +
                "[Frozen phase lemma](https://github.com/the-omega-institute/trureturing/blob/ae8466b0728f600f9598a2b2d309bec0f302bd52/D5/S3/Quantum/BlockNorm/BilinearRectangle.lean#L42-L59).")),
            Paragraph(Text("Write e(w) = (Re w, Im w) and Je(w) = (−Im w, Re w). For a unit w these are " +
                "orthonormal and form a positively oriented pair. With o = conj(l), undo the rotations to get " +
                "f(w) = o(s Re(conj(r)w) + it Im(conj(r)w)). The two coordinates of conj(r)w are the dot products " +
                "with e(r) and Je(r), respectively. Thus M = s e(o)e(r)ᵀ + t Je(o)Je(r)ᵀ. " +
                "The formula covers two zero amplitudes, a single zero amplitude, equal nonzero norms (rank one), " +
                "and negative t. The construction uses no division by either mode.")),
            Paragraph(Text("Take arbitrary u, v, p, q ∈ ℝ³ with u·u = v·v = p·p = q·q = 1 and " +
                "u·v = p·q = 0, where the dot product sums the three coordinate products. " +
                "For any supplied pair u, v, mix(x,y;u,v) is the vector xu+yv. " +
                "Lift e(o), Je(o) through mix on u, v to obtain X, Y, and lift e(r), Je(r) on p, q to obtain P, Q. " +
                "The domain and range planes can be chosen independently. By bilinearity and the six supplied dot " +
                "conditions, each mix preserves dot products of the planar axes, giving X·X = Y·Y = P·P = Q·Q = 1 " +
                "and X·Y = P·Q = 0. Expanding the two outer products in the supplied coordinates gives " +
                "a uᵢpⱼ + b uᵢqⱼ + c vᵢpⱼ + d vᵢqⱼ = s XᵢPⱼ + t YᵢQⱼ for every i, j in {0,1,2}.")),
            Paragraph(Text("For real 2-by-k matrices U, V on any finite column type k, including the empty type, " +
                "suppose their literal product UVᵀ equals M. Put S = (UᵀU)(VᵀV), T = tr S, and " +
                "R = (T²−tr(S²))/2, also denoted Q in Zhang's account. The cap " +
                "|s|+|t| = s+|t| ≤ 2 holds exactly when T ≤ 4 and 4R ≤ (4−T)². To see both inequalities, use " +
                "s+|t| = 2 max(|A|,|B|). This gives the two disks (a+d)²+(c−b)² ≤ 4 and " +
                "(a−d)²+(c+b)² ≤ 4. For F = a²+b²+c²+d² and D = ad−bc their left sides are F+2D and F−2D. " +
                "Their conjunction is F+2|D| ≤ 4. Equivalently, F ≤ 4 and 4D² ≤ (4−F)², " +
                "since 2|D| ≤ 4−F can be squared and recovered when the slack 4−F is nonnegative.")),
            Paragraph(Text("Both trace identities used to pass from M to the factors hold for U and V with arbitrary " +
                "finite row types and a common finite column type over a commutative semiring. " +
                "Set C = (UVᵀ)(UVᵀ)ᵀ and L = U(VᵀV), so C = LUᵀ and S = UᵀL. Cycling the final Uᵀ " +
                "to the front in each trace gives tr C = tr S and tr(C²) = tr(S²). For the literal real two-row " +
                "product, C = MMᵀ and its trace is F. For a real two-by-two matrix C, expanding the trace " +
                "and determinant gives ((tr C)²−tr(C²))/2 = det C. At C = MMᵀ, multiplicativity and transpose " +
                "invariance of the determinant give det C = (ad−bc)². Hence T = F and R = D². " +
                "The Gram equivalence requires neither a common frame nor commutation of the Grams, " +
                "and allows singular factors and every rank.")),
            Paragraph(Text("Wenlin Zhang (AlyciaBHZ) established the common input plane and projector Gram readouts. " +
                "[Original submission](https://github.com/the-omega-institute/trureturing/pull/41715), " +
                "[original registration](https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7511333344), " +
                "[source commit](https://github.com/the-omega-institute/trureturing/commit/00090775effa796f0835832bc2ddd9b2b4c5d12d), " +
                "[deposited head](https://github.com/the-omega-institute/trureturing/commit/773d2e79a72b1ac1e6b7d7b07ca7a5dbe5bad76d), " +
                "[recovery scope](https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7862125751).")),
            Paragraph(Text("Let B and D be real 3-by-4 matrices and identify vectors with their Euclidean coordinates. " +
                "Suppose D is onto, d ≠ 0 and Dd = 0. Rank-nullity gives ker D = span(d), " +
                "and the transpose-adjoint identity Matrix.toEuclideanLin_conjTranspose_eq_adjoint with " +
                "LinearMap.orthogonal_ker gives im Dᵀ = d⊥ = {x : d·x = 0}. The rank of Dᵀ equals " +
                "the rank of D by Matrix.rank_transpose, so Dᵀ is injective. For arbitrary B, " +
                "LinearMap.ker_comp, Submodule.equivMapOfInjective and Submodule.map_comap_eq yield " +
                "the linear equivalence ker(BDᵀ) ≃ ker B ∩ d⊥ over ℝ. Its forward map is x ↦ Dᵀx. " +
                "For y in the intersection the inverse takes the unique x such that Dᵀx = y, which satisfies BDᵀx = By = 0. " +
                "If also b ≠ 0 and ker B = span(b), rank(BDᵀ) = 2 exactly when d·b = 0. " +
                "Indeed rank-nullity on the three-dimensional domain gives a one-dimensional cross kernel " +
                "exactly when span(b) ∩ d⊥ has dimension one, equivalently when b belongs to d⊥. " +
                "This criterion holds for nonzero generators of arbitrary length.")),
            Paragraph(Text("For arbitrary b,d with Bb = 0 and Dd = 0, use outer-product multiplication to obtain " +
                "B(bbᵀ) = 0 and (ddᵀ)Dᵀ = 0. Thus B(I₄−bbᵀ−ddᵀ)Dᵀ = BDᵀ, including zero or " +
                "unnormalized generators. Any real 4-by-2 matrix E with EEᵀ = I₄−bbᵀ−ddᵀ then gives " +
                "(BE)(DE)ᵀ = BDᵀ. Separately, assume ker B = span(b), EᵀE = I₂ and Eᵀb = 0. " +
                "If BEx = 0, then Ex is a scalar multiple of b, and applying Eᵀ gives x = 0. " +
                "Hence BE is injective as a map from ℝ² to ℝ³, including the case b = 0. " +
                "The corresponding assumptions for D yield injectivity of DE independently.")),
            Paragraph(Text("When b·b = d·d = 1 and b·d = 0, extend the prescribed pair to an orthonormal basis " +
                "by Orthonormal.exists_orthonormalBasis_extension_of_card_eq. Write its coordinate matrix as Q = [b d E]. " +
                "The identities QᵀQ = I₄ and QQᵀ = I₄ give EᵀE = I₂, Eᵀb = Eᵀd = 0 and " +
                "EEᵀ = I₄−bbᵀ−ddᵀ. The common input plane is b⊥ ∩ d⊥, and its orthogonal projector " +
                "is fixed even when its frame E varies. In particular, suppose D is onto, the exact kernels " +
                "of B and D are span(b) and span(d) for unit b and d, and rank(BDᵀ) = 2. " +
                "The rank criterion supplies perpendicularity. The same E satisfies both frame identities, " +
                "the literal cross-factor identity (BE)(DE)ᵀ = BDᵀ and the separate injectivity of both image maps.")),
            Paragraph(Text("For arbitrary real 4-by-4 G and real 4-by-2 E, let P = EEᵀ and define " +
                "score_P(M) = ((tr(PM))²−tr((PM)²))/2 for real 4-by-4 M. Cycle the trace and " +
                "squared trace of (EᵀG)E to E(EᵀG) = PG by Matrix.trace_mul_comm and associativity. " +
                "The frozen D5.S0.Observation.MatrixTracePowerSum.trace_pow_add_two at n = 0, with tr(I₂) = 2, " +
                "gives det Z = ((tr Z)²−tr(Z²))/2 for every real 2-by-2 Z. Therefore det(EᵀGE) = score_P(G). " +
                "This includes nonsymmetric G, singular E and non-idempotent P. " +
                "[Frozen trace recurrence](https://github.com/the-omega-institute/trureturing/blob/a2bb2420d8bbe4f766598a2038ace2fb5753ac3d/D5/S0/Observation/MatrixTracePowerSum.lean).")),
            Paragraph(Text("For arbitrary real 3-by-4 B,D and real 4-by-2 E, suppose P = EEᵀ and " +
                "(BE)(DE)ᵀ = BDᵀ. Write C = BDᵀ, G = BᵀB, H = DᵀD. The rectangular cyclic-trace identity " +
                "above gives T = tr(CCᵀ) = tr(GH) for all B,D. With U = BE, V = DE, A = UᵀU and J = VᵀV, " +
                "the factor identity gives CCᵀ = (UJ)Uᵀ. Cycling the first and squared traces to AJ and applying " +
                "the two-dimensional trace recurrence gives R = (T²−tr((CCᵀ)²))/2 = det(AJ). " +
                "By Matrix.det_mul, A = EᵀGE and J = EᵀHE, this equals score_P(G) score_P(H). " +
                "The factor equality bounds rank(C) by two, so R is the product of the two squared singular values " +
                "with zero modes included. The formula permits singular factors and E of rank zero or one. " +
                "For the orthonormal kernel-plane construction P is its canonical projector, so the readouts " +
                "depend on the plane independently of the common input coordinates.")),
            Paragraph(Text("Zhang reported an exact replay of 1,248 abstract full-row-rank rational pairs, " +
                "624 with perpendicular kernel lines and 624 with nonperpendicular kernel lines. " +
                "The original coordinates and replay code are unavailable in the checked sources, so those controls " +
                "remain author-reported. The rank criterion and Gram identities concern these abstract cross factors. " +
                "Applying them to the actual Pauli tensor requires the normalized physical spinor data, the sector " +
                "support and coefficient identifications, and the corresponding PSD assembly. Joint compatibility " +
                "of the normalized common-C3 spinor data and unrestricted MUB6 remain open.")),
            Paragraph(Text("For the physical application, take four pairs of independently unit-normalized spinors " +
                "and write Qphys for their crossed complement from actual_complement_as_tensor above. Supply two " +
                "orthonormal support pairs for the coefficient tensor formed from the very same spinors. " +
                "In these plane coordinates require the actual coefficients to be a, b, c, d and require UVᵀ = M. " +
                "In particular, the actual Pauli tensor must be the lift of the displayed ambient coefficients. " +
                "Here PA(w) has diagonal w₂, −w₂ and off-diagonal w₀−iw₁, w₀+iw₁, and DOT is the " +
                "three-coordinate dot product above. By real linearity of PA and the entrywise decomposition, " +
                "the actual Pauli tensor is exactly s(PA(X) ⊗ PA(P)) + t(PA(Y) ⊗ PA(Q)). " +
                "With this identity and the six dot conditions, apply actual_complement_two_mode_cap above with " +
                "mode coefficients s and t. It gives Qphys positive semidefinite exactly when |s|+|t| ≤ 2, " +
                "hence exactly when both Gram inequalities hold.")),
            Paragraph(Text("Zhang's written rational unit-Bloch fixture reports noncommuting Grams and orthogonal " +
                "kernel lines of the rank-three Grams, with T = 72/25 and squared-cap excess " +
                "4R−(4−T)² = 1422896/390625. These scalar values give 4−T = 28/25 and " +
                "R = (1422896/390625 + (28/25)²)/4 = 478224/390625. Substituting into " +
                "tr(S²) = T²−2R gives 2283552/390625. The positive excess violates the second Gram inequality " +
                "while the first holds. The available fixture sources omit the coordinates, so the original " +
                "unit columns, commutator, ranks and kernel orthogonality " +
                "remain attributed to Zhang and unreplayed. " +
                "[Fixture registration](https://github.com/the-omega-institute/trureturing/issues/39201#issuecomment-7510368084).")),
            Paragraph(Text("Zhang also reported an exact rational interval replay excluding the common real Hadamard " +
                "joint-eigenframe slice with three rank-three sector Grams and orthogonal kernels, including unbalanced " +
                "profiles. The reported [0,3]³ certificate has 688 splits and 689 leaves (14 PSD, 331 paired Heron, " +
                "344 cap) and depth 16. The original registration records this written certificate and its replay. " +
                "The exclusion concerns that slice.")),
            Paragraph(Text("For general physical inputs to the literal chart, supplying the orthonormal support " +
                "frames and matching literal coefficients and factors remains open. Physical assembly of the chart, " +
                "the all-sector positive semidefiniteness argument for arbitrary common-C3 inputs, " +
                "general shared-frame existence, and unrestricted MUB6 also remain open.")))));
}
