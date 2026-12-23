using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class InertIndexCertificateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite arithmetic endpoints for the auxiliary inert common-index certificate",
        H("Finite arithmetic endpoints for the auxiliary inert common-index certificate"), Blocks(
            Describe.Lean(DescribeId.Create("wss-inert-index-balanced-lower"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertIndexCertificate.balanced_collision_lower"),
                H("The balanced collision baseline is a lower bound for every occupancy vector"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Twice the excess over the floor-and-remainder baseline is the sum of consecutive-integer products in the deviations from the lower load. Those products are nonnegative for every integral occupancy, including loads below the baseline."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-inert-index-paired-shortfall"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertIndexCertificate.even_pair_shortfall"),
                H("Complete the paired allocation one increment per Frobenius orbit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A fixed child first receives its even floor, and each conjugate child its ordinary floor. The shortfall is even and smaller than twice the orbit count, so each selected child orbit consumes one two-point increment."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-inert-index-rational-variance"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertIndexCertificate.one_level_budget"),
                H("Adding the one rational point retains a uniform variance bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("On a finite set of Q bins, let the real deviations f sum to zero and satisfy `|f(w)|≤8/3` at every bin w. Adding one point at any selected bin and subtracting `1/Q` from every updated deviation to recenter gives half the centered square sum at most `(32/9)Q+19/6`."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-inert-index-seven-budget"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/InertIndexCertificate.across_levels_sandwich"),
                H("The excess over the summed collision baseline is at most seven times the degree"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For N≥0, suppose the total bin budget is at most 4N/3, the number of levels is at most N/4, and the terminal excess is between zero and N. Each level i must satisfy 0≤Cᵢ−Sᵢ≤(32/9)bᵢ+19/6. The total collision cost plus the terminal excess then lies between the summed baseline and that baseline plus 7N."))), DescribeRole.Theorem),
            FiniteModel(), PairedAllocation(), TerminalAndBudget(), LogarithmicLaw(), ThirteenPoints(), ReflectionField())));

    private static DocumentBlock FiniteModel() => new DocumentBlock.Section(H("Written proof of the finite collision model"), Blocks(
        Paragraph(Text(
            "The finite certificate, sharpness example and conditional common-index application are due to Wenlin Zhang (AlyciaBHZ). The arguments below are written proofs. The displayed Lean theorems supply arithmetic bounds under their stated hypotheses. "
            + "[Original Scribe](https://github.com/the-omega-institute/trureturing/blob/65d6943d79d0839f4b5c78f6676a190cc074278f/Blueprint/D5/S3/Arith/CyclotomicFields/InertIndexCertificate.scribe.cs) · "
            + "[Original Lean](https://github.com/the-omega-institute/trureturing/blob/65d6943d79d0839f4b5c78f6676a190cc074278f/D5/S3/Arith/CyclotomicFields/InertIndexCertificate.lean) · "
            + "[Arithmetic lemmas](https://github.com/the-omega-institute/trureturing/blob/49b80db273600c5489cb65a855de868e655ef5e2/D5/S3/Arith/CyclotomicFields/InertIndexCertificate.lean)")),
        Paragraph(Text(
            "Let q≥2 be an integer, b=q², M=b−q and g=M/2. Take an alphabet A of b symbols whose involution σ has q fixed symbols and g free pairs. "
            + "The nodes at depth j are the words in Aʲ with σ acting on each symbol. Choose a fixed symbol 0 and mark the word zⱼ=0ʲ at each depth, including the root. "
            + "A configuration for positive odd N is a σ-invariant subset of N distinct depth-D leaves with exactly one fixed leaf, z_D. "
            + "The load x(w) counts selected leaves extending w. The root has load N, every parent load is the sum of its child loads, and conjugate nodes have equal loads. "
            + "Among fixed nodes, precisely the marked node has odd load at each depth, since the other selected leaves occur in conjugate pairs. "
            + "Conversely, nonnegative integer loads satisfying these laws and ending in 0 or 1 give a configuration by selecting the unit leaves. "
            + "A unit free leaf can be extended with its mate by mirrored choices, and the marked leaf along the marked path. These extensions preserve cost. Relabelling fixed children allows any prescribed fixed path.")),
        Paragraph(Text(
            "Write c(t)=t(t−1)/2 and Qⱼ=bʲ. The cost at depth j≥1 is Cⱼ=Σ_w c(x(w)), summed over all Qⱼ nodes, including empty bins. "
            + "The total C=Σⱼ Cⱼ counts each unordered pair once per common nonempty prefix. Costs after the leaf depth are zero. "
            + "Write N=Qⱼkⱼ+rⱼ with 0≤rⱼ<Qⱼ and put Sⱼ=Qⱼc(kⱼ)+rⱼkⱼ. By `balanced_residual`, half the doubled-cost residual gives "
            + "`Cⱼ−Sⱼ = Σ_w (x(w)−kⱼ)(x(w)−kⱼ−1)/2`. Each summand is nonnegative for integer loads, with equality exactly at kⱼ or kⱼ+1. "
            + "Equality at a level thus means that all loads take those two values, with rⱼ high bins by the level total. "
            + "For J=⌊log_b N⌋ set S=Σ_{j=1}^J Sⱼ, since Sⱼ=0 for j>J. Every configuration has cost at least S. "
            + "Let μ_tree(q,N) be the minimum cost over finite configurations. The construction below gives a nonempty set of such costs, and the minimum exists by integrality."))));

    private static DocumentBlock PairedAllocation() => new DocumentBlock.Section(H("Written proof of paired allocation and level costs"), Blocks(
        Paragraph(Text(
            "Start with X=N−1 points and reserve the marked point. Put X at the root and distribute the paired loads y down to depth J, keeping loads even at fixed nodes and equal at conjugates. "
            + "For each free parent pair of equal load m, write m=bh+r with 0≤r<b. Give r children of one parent load h+1 and the others h. Copy these loads by reflection to the mate's children.")),
        Paragraph(Text(
            "At a fixed parent of even load m=bh+r, set ε=h mod 2. First give every fixed child the nonnegative even load h−ε and each free child load h. "
            + "The shortfall d=r+qε is even because the provisional sum and m are even. Since d<b+q=2(q+g), there are s=d/2<q+g increments of size two to place. "
            + "Choose t=min(q,s) fixed children and s−t free pairs. The first number is at most q and the second at most g. Add two to each chosen fixed child and one to each member of each chosen pair. "
            + "The added total is 2s=d. Parity and conjugacy are preserved. This realizes `even_pair_shortfall` and `paired_increment_allocation` on the child sets. "
            + "Processing each parent orbit once uses disjoint child sets and preserves every parent sum.")),
        Paragraph(Text(
            "Free children have load h or h+1, and fixed children h−ε or h−ε+2. Each differs from m/b=h+r/b by strictly less than 2, as in `local_fixed_discrepancy` and `local_free_discrepancy`. "
            + "The only potential equality is a fixed increment of two when ε=r=0, in which case s=0. For a child at depth j the deviation from X/bʲ is bounded by its deviation from m/b plus the parent's deviation from `X/b^(j−1)` divided by b. "
            + "Starting at zero root deviation, `propagate_discrepancy` gives a strict bound of 8/3 at each positive depth because b≥4 and `2+(8/3)/b≤8/3`. "
            + "Thus at every 1≤j≤J the deviations f(w)=y(w)−X/Qⱼ sum to zero and satisfy |f(w)|≤8/3.")),
        Paragraph(Text(
            "Place the reserved point along the same marked path at every level, so the actual loads x(w)=y(w)+1_{w=zⱼ} still satisfy all parent sums. "
            + "The centered deviations are f(w)+1_{w=zⱼ}−1/Qⱼ. Expanding and using Σ_w f(w)=0 gives their square sum as `Σ_w f(w)² + 2f(zⱼ) + 1 − 1/Qⱼ`. "
            + "By `add_rational_point_variance` and `one_level_budget` its half is at most `(32/9)Qⱼ + 8/3 + 1/2 = (32/9)Qⱼ + 19/6`. "
            + "The identity `centered_collision` expresses Cⱼ as N²/(2Qⱼ)−N/2 plus that halved square sum. "
            + "By `balanced_closed_form`, `Sⱼ = N²/(2Qⱼ) − N/2 + rⱼ(Qⱼ−rⱼ)/(2Qⱼ)`. The last term is nonnegative, so `0≤Cⱼ−Sⱼ≤(32/9)Qⱼ+19/6`."))));

    private static DocumentBlock TerminalAndBudget() => new DocumentBlock.Section(H("Written proof of terminal splitting and the 7N bound"), Blocks(
        Paragraph(Text(
            "At depth J the paired-only mean is X/bᴶ<b, so every paired load m is less than b+8/3 and hence at most b+3. For J=0 use m=X<b at the root. "
            + "At a fixed parent m is even, so `terminal_pair_capacity` gives m≤b+q. Indeed for q=2 the even bound m≤7 gives m≤6, and for q≥3 use b+3≤b+q. "
            + "Choose m/2 of the q+g child orbits. Put two points at each chosen fixed child or one at each member of a chosen free pair, leaving other children empty. "
            + "For each free parent pair use the quotient and remainder split under one parent and reflect under its mate. Since m≤b+3≤2b, each child load is at most two.")),
        Paragraph(Text(
            "At depth J+1 add the reserved point at z_{J+1}. The marked load is now 1 or 3, and every other load is at most 2. "
            + "Because c(t)≤t for t=0,1,2,3, the terminal cost T=C_{J+1} satisfies 0≤T≤N. At depth J+2 split each unmarked fixed double into a free pair of unit children. "
            + "Split a marked triple into one such pair and the marked unit child, and send a marked singleton to the marked child. Empty bins stay empty. This uses g≥1. "
            + "Under one parent in each free pair use distinct children for its at most two points and mirror the choice under its mate. Parent sums hold throughout. "
            + "The depth-J+2 unit loads give N distinct leaves with precisely one fixed leaf, and contribute zero cost. Further depths also cost zero.")),
        Paragraph(Text(
            "The geometric sum satisfies `Σ_{j=1}^J Qⱼ ≤ (b/(b−1))bᴶ ≤ 4N/3`. For J≥1, induction gives 4J≤4ᴶ≤bᴶ≤N, and J=0 also satisfies J≤N/4. "
            + "These are the inputs of `geometric_bin_level_bounds` and `across_levels_sandwich`. The excess of the constructed tree is bounded by "
            + "`(32/9)(4N/3) + (19/6)(N/4) + N = (1411/216)N < 7N`. Together with the universal lower bound this yields `S ≤ μ_tree(q,N) ≤ S+7N`."))));

    private static DocumentBlock LogarithmicLaw() => new DocumentBlock.Section(H("Written corollary for the two-term logarithmic law"), Blocks(
        Paragraph(Text(
            "Let θ=log_b N−J, R=Σ_{j=1}^J rⱼ(Qⱼ−rⱼ)/(2Qⱼ) and E=μ_tree(q,N)−S. We have 0≤θ<1 and 0≤E≤7N. "
            + "Summing the exact balanced identity with `Σ_{j=1}^J b^(−j)=(1−b^(−J))/(b−1)` gives "
            + "`μ_tree(q,N) = N²/[2(b−1)] − (N/2)log_b N − N²/[2(b−1)bᴶ] + Nθ/2 + R + E`.")),
        Paragraph(Text(
            "Here 0≤R≤(1/8)Σⱼ Qⱼ≤N/6, 0≤Nθ/2<N/2 and `0<N²/[2(b−1)bᴶ]<bN/[2(b−1)]≤2N/3` since N<b^(J+1). "
            + "Therefore if `L=N²/[2(q²−1)]−(N/2)log_(q²) N`, then `−2N/3≤μ_tree(q,N)−L≤23N/3`. "
            + "In particular the absolute remainder is at most 8N, uniformly in q and N, including J=0."))));

    private static DocumentBlock ThirteenPoints() => new DocumentBlock.Section(H("Written proof of the exact cost for thirteen points at q=2"), Blocks(
        Paragraph(Text(
            "For q=2 and N=13, b=4 and J=1 give k₁=3, r₁=1 and S=4·3+3=15. A first-level cost at most 15 forces the balanced loads 3 or 4, with exactly one high bin. "
            + "The marked fixed bin is odd, the unmarked fixed bin is even, and the free pair has equal loads. In that order the only vector is (3,4,3,3). "
            + "The unmarked bin of load 4 has two even fixed children and a free pair. Zero child cost would force both fixed children empty and each free child to have at most one point. "
            + "Their capacity would then be two, so at least one collision is forced. If the first level is unbalanced it already costs at least 16 by integrality. "
            + "The second level alone can have zero cost by selecting its marked node and all twelve free nodes. The two independent level minima fail the shared parent sums.")),
        Paragraph(Text(
            "To attain 16, use (3,4,3,3) at depth one. Use the child vector (1,0,1,1) under the marked parent, with the first child marked, and (2,0,1,1) under the unmarked parent. "
            + "Under one free parent use three distinct children of load one, and mirror them under its mate. The only depth-two collision is the fixed double. "
            + "Split it into a free pair at depth three, extend the marked singleton along the marked path, and extend free singletons by mirrored children. "
            + "The resulting thirteen distinct leaves cost 15+1=16. This calculation concerns the finite alphabet."))));

    private static DocumentBlock ReflectionField() => new DocumentBlock.Section(H("Written conditional application to the common index of a reflection field"), Blocks(
        Paragraph(Text(
            "Suppose p>5 is prime, n≥1 and N=pⁿ. Take a genuine dihedral Galois extension L/ℚ of order 2N with quadratic subfield F=ℚ(√5) and reflection subgroup H of order two. "
            + "Use the field K=Lᴴ of degree N. Let q≠p be a rational prime inert in F (q≡2 or 3 mod 5, including 2 and 3) and unramified in L/ℚ. "
            + "For golden anti-ray layers of conductor supported at p over F, q≠p and q≠5 ensure the unramified condition. In the conditional golden conductor ladder the layer range is "
            + "`1≤n≤v_p(F_{p−(5/p)})−1`, with F_m the Fibonacci number and (5/p) the Legendre symbol, as stated in the [written class-field assembly in #42019](https://github.com/the-omega-institute/trureturing/pull/42019). "
            + "The argument uses the existing field and the stated ramification hypotheses. The finite arithmetic endpoints are documented in the [pinned GoldenDiscriminantLadder Scribe](https://github.com/the-omega-institute/trureturing/blob/9f511e0693aa3d31bd83d9e80a206a1b9a385645/Blueprint/D5/S3/Arith/CyclotomicFields/GoldenDiscriminantLadder.scribe.cs).")),
        Paragraph(Text(
            "The Frobenius at q acts nontrivially on F, so it is outside the rotations in Gal(L/ℚ) and is a reflection of order two. On the cosets of H, identified with ℤ/Nℤ, its action is t↦a−t for some a. "
            + "Since N is odd, 2t=a gives exactly one fixed point and the other embeddings are paired. At an unramified prime the Frobenius orbit lengths are the residue degrees. "
            + "Thus `K⊗ℚ_q ≅ ℚ_q × E^((N−1)/2)` and `O_K⊗ℤ_q ≅ ℤ_q × O_E^((N−1)/2)` by unramified local decomposition, where E/ℚ_q is the unramified quadratic extension and the O's denote rings of integers.")),
        Paragraph(Text(
            "Normalize the valuation by v_q(q)=1. The Teichmüller representatives of 𝔽_{q²}, including zero, give unique expansions modulo qᴰ by repeatedly lifting the residue digit and dividing the difference by q. "
            + "Frobenius acts digitwise, with q fixed symbols from 𝔽_q and (q²−q)/2 free pairs. A rational coordinate contributes a marked fixed path and each quadratic coordinate contributes a pair (a,σa). "
            + "Conversely a finite configuration gives local integral coordinates by lifting the marked word in ℤ_q and one representative per free pair in O_E, with its mate obtained by Frobenius. "
            + "The distinct words give distinct residues of all coordinates and their conjugates modulo qᴰ.")),
        Paragraph(Text(
            "For an integral primitive α in K, its N embedded roots αᵢ in E are distinct. At sufficiently large depth D their words are distinct, with just the rational coordinate fixed because each nonrational coordinate is distinguished from its conjugate. "
            + "The Vandermonde discriminant of ℤ[α] is the product of `(αᵢ−αⱼ)²` over i<j, and disc(O_K) has q-valuation zero. "
            + "The discriminant/index identity therefore gives `v_q([O_K:ℤ[α]]) = Σ_{i<j} v_q(αᵢ−αⱼ) = C`. The last equality counts the shared nonempty prefixes of each pair. "
            + "The squared differences and squared index cancel the factor of two against each other. Hence the q-valuation μ_q(K) of the gcd of the indices of integral primitive generators is at least μ_tree(q,N).")),
        Paragraph(Text(
            "Conversely lift an optimal finite configuration of depth D to local coordinates as above. The maximal-order decomposition identifies its residue data with a class of O_K/qᴰO_K, since completion gives the same finite quotient. "
            + "Any integral lift α has all N embedded roots distinct modulo qᴰ, so it is primitive. A smaller degree would repeat a root. All difference valuations are below D and are preserved by the lift. "
            + "Thus μ_q(K)=μ_tree(q,N), giving the finite and logarithmic bounds for K under these hypotheses. For any finite nonempty set of such auxiliary primes, choose an optimum and a depth at each prime. "
            + "The ideals qᴰO_K are pairwise comaximal, so the Chinese remainder theorem gives one integral primitive α attaining the respective minima simultaneously in this field.")),
        Paragraph(Text(
            "Actual golden anti-ray layer existence, the class-field identification and conductor/ramification converse, and the existence, evaluation or exclusion of Wall–Sun–Sun primes are open here. "
            + "The inert norm and principality problem concerns separate field data."))));
}
