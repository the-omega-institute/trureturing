using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class AuxiliaryInertSharpDigitsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local digit compatibility in the auxiliary inert tree",
        H("Local digit compatibility in the auxiliary inert tree"), Blocks(
            Describe.Lean(DescribeId.Create("wss-inert-digit-even"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.even_prefix"),
                H("Even prefixes have a sharp upper digit bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With even M, both fixed-parent allocations exist exactly when the digit r is at most M."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-inert-digit-odd"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.odd_prefix"),
                H("Odd prefixes have a sharp lower digit bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For even M, q≥1 and a legal digit r<M+q, the two forced fixed-child counts are q and q−1. Both allocations exist exactly when r≥q−1."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-inert-digit-scan"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.scan_correct"),
                H("Two parity states decide all local allocations"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For q≥2, even M and radix M+q, the scan carries the prefix parity and decides the local feasibility conditions on the supplied digit list. The singleton case uses the separate marked-root condition. Constructing a finite tree from the local choices requires a further argument."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wss-inert-digit-trap"), DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.trap_sum"),
                H("Every unmarked fixed parent pays for an incompatible level"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For even M and each bin with even occupancy k and nonnegative child-collision cost c, assume c=0 implies k≤M. The summed doubled collision excess `twiceTotalTrap M bins` is then at least twice the number of bins. Equivalently, the actual collision excess is at least the number of bins."))), DescribeRole.Theorem),
            DigitConditions(), GlobalRealization(), ExactTrap(), AcceptedSizes())));

    private static DocumentBlock DigitConditions() => new DocumentBlock.Section(H("Written proof of literal digits and local child allocations"), Blocks(
        Paragraph(Text(
            "The exact digit criterion, trap family and size count are due to Wenlin Zhang (AlyciaBHZ). The written proofs below use the displayed Lean results for local allocation and arithmetic. "
            + "[Original Scribe](https://github.com/the-omega-institute/trureturing/blob/6abff6b597fae6a9c8ae2b27b196cfa36f96ff90/Blueprint/D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.scribe.cs) · "
            + "[Original Lean](https://github.com/the-omega-institute/trureturing/blob/6abff6b597fae6a9c8ae2b27b196cfa36f96ff90/D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.lean) · "
            + "[Local compatibility lemmas](https://github.com/the-omega-institute/trureturing/blob/49b80db273600c5489cb65a855de868e655ef5e2/D5/S3/Arith/CyclotomicFields/AuxiliaryInertSharpDigits.lean)")),
        Paragraph(Text(
            "Use the finite model of InertIndexCertificate. For integer q≥2 take b=q², M=b−q and g=M/2. Alphabet symbols form q fixed symbols and g conjugate pairs, with involution acting coordinatewise on words. "
            + "Loads count N distinct selected leaves in a configuration with one marked fixed leaf and all other leaves paired. At each depth the marked fixed load is odd, all other fixed loads even, and conjugate loads equal. "
            + "Each parent load is its child sum. The cost C is the sum of c(x)=x(x−1)/2 over bins at positive depths, and S is the sum of the balanced level costs. "
            + "The nonnegative consecutive-integer residual at each bin implies that C=S exactly when each level has only loads h or h+1, where h is the floor of N divided by the bin count and the level remainder gives the number of high loads.")),
        Paragraph(Text(
            "Let d≥1 and 0<N<bᵈ be odd. Put hⱼ=⌊N/bʲ⌋ for 0≤j≤d and write h_{j−1}=bhⱼ+rⱼ, with 0≤rⱼ<b. Scan the d literal digits [r_d,…,r₁] from high to low, allowing leading zeros. "
            + "The prefix before reading rⱼ equals hⱼ, since h_d=0, and after it equals h_{j−1}. Thus `nextParity_sound` gives the update from p=hⱼ mod 2 to p′=(bp+rⱼ) mod 2. "
            + "Here b≡q mod 2. The level remainder at depth j is N mod bʲ, while rⱼ is the single digit obtained by dividing h_{j−1} by b.")),
        Paragraph(Text(
            "At a balanced positive parent depth j−1≥1 both fixed types occur, one marked and q^(j−1)−1 unmarked, including bins of load zero. "
            + "The even unmarked load is h_{j−1}+p′ and the odd marked load is h_{j−1}+1−p′. For any parent of load h_{j−1}+δ, exactly rⱼ+δ children must have the high load hⱼ+1, with other children at hⱼ. "
            + "If hⱼ is even, the forced numbers of high fixed children under the unmarked and marked parents are 0 and 1, respectively. If hⱼ is odd they are q and q−1, since the marked child must have odd load. "
            + "The remaining high children have to fill whole free pairs. For F forced high children and T high children in total, `PairFill M F T` means T=F+2k for some k with 0≤2k≤M. "
            + "Equivalently, F≤T≤F+M and T≡F mod 2.")),
        Paragraph(Text(
            "Writing r=rⱼ, the two totals are r+p′ and r+1−p′. For even hⱼ, p′=r mod 2 and the targets with forced counts (0,1) are both feasible exactly when r≤M by `even_prefix`. "
            + "For odd hⱼ, p′=(q+r) mod 2 and the targets with forced counts (q,q−1) are both feasible exactly when r≥q−1 by `odd_prefix`, using the digit bound r<b=M+q. "
            + "For free parents either δ in {0,1} is possible. Choose r+δ≤b distinct high children under one parent and reflect them under its mate.")),
        Paragraph(Text(
            "At the actual root j=1 the only parent is marked and its exact load is h₀=N, so δ=0. There must be r₁ high children and the final prefix N must be odd. "
            + "If h₁ is even, the forced fixed count is one and r₁ is odd, so `even_prefix_root` gives precisely r₁≤M+1. "
            + "If h₁ is odd, the forced fixed count is q−1 and r₁≡q−1 mod 2. Legality gives r₁≤b−1=q−1+M, so `odd_prefix_root` gives precisely r₁≥q−1. "
            + "This is the last-digit condition in `accepts`."))));

    private static DocumentBlock GlobalRealization() => new DocumentBlock.Section(H("Written proof of the equivalence between the digit test and attaining S"), Blocks(
        Paragraph(Text(
            "For a legal length-d radix-b representation with 0<N<bᵈ and N odd, the finite minimum μ_tree(q,N) equals S if and only if `accepts b q M 0 [r_d,…,r₁] = true`. "
            + "The Lean theorem `scan_correct` identifies the scan with the local predicate `compatible`. The tree directions follow from the shared parent sums and the allocations above.")),
        Paragraph(Text(
            "For necessity, take a configuration of cost S. If its depth is less than d, extend marked and free leaves by the marked path and mirrored children respectively, preserving cost. "
            + "If its depth exceeds d, the depth-d loads are already 0 or 1 since h_d=0 and equality holds throughout, so truncation preserves cost and distinctness. "
            + "At every parent in the depth-d tree the child sum now forces the corresponding high count. The fixed-node parities give both local conditions at each positive parent depth and the marked-root condition at depth zero. Thus the digit scan accepts.")),
        Paragraph(Text(
            "For sufficiency, use the verified local conditions in reverse scan order, starting with digit r₁ at the root of load N. Fill its forced fixed children and choose the required number of whole free pairs. "
            + "At each successive depth use the allocation for each fixed parent's type and the mirrored allocation for each free orbit. Inductively every parent has one of its two balanced loads, with the indicated parity at fixed nodes and equality at conjugates. "
            + "The local rules therefore apply to all parents, and disjoint child sets allow their choices simultaneously. The marked child follows the same fixed path at every depth. "
            + "Every child sum realizes its parent load, so the level total stays N and forces the correct number of high bins. At depth d, h_d=0, hence loads are 0 or 1. "
            + "The marked leaf is the unique fixed leaf of load one, and the other unit leaves occur in pairs. All N leaves are distinct, every level cost is its balanced value, and there are no later collisions."))));

    private static DocumentBlock ExactTrap() => new DocumentBlock.Section(H("Written proof of the exact q−1 trap and its attaining tree"), Blocks(
        Paragraph(Text(
            "For every integer q≥2 in the literal alphabet take `N=b(M+1)+(q−1)=q²(q²−q+1)+(q−1)`. Both digits are legal, and N is odd since M is even and b≡q mod 2. "
            + "Since b≤N<b², the balanced baseline is `S=b·c(M+1)+(q−1)(M+1)`. By `symbolic_trap` the first ordinary digit M+1 is rejected from parity zero because it exceeds M.")),
        Paragraph(Text(
            "For an arbitrary configuration consider each of the q−1 unmarked fixed children of the root. Let k be its even load and c_child its nonnegative immediate child collision cost. "
            + "If c_child=0, all its q even fixed children must be empty and its M free children have load at most one. Hence k≤M, which gives the capacity premise of `trap_bin_cost` and `trap_sum`. "
            + "The first-level residual at this bin is `(k−(M+1))(k−(M+2))/2`. If k≤M it is at least one because M+1−k≥1 and M+2−k≥2. "
            + "If k>M, then k≥M+2 by parity, the residual is nonnegative, and c_child≥1 by capacity and integrality. "
            + "In either case the residual plus child cost is at least one. These q−1 terms use disjoint child sets. All other residuals and later costs are nonnegative, so `C−S≥q−1`, including for unbalanced first levels.")),
        Paragraph(Text(
            "To attain the bound use load M+1 at the marked fixed bin and every free bin, and load M+2 at each unmarked fixed bin at depth one. This is balanced and gives all required parities, equal paired loads and total N. "
            + "Under the marked parent choose its marked unit child and give each free child load one, leaving the other fixed children empty. Under each unmarked fixed parent put a double in one fixed child, a unit in every free child and zero elsewhere. "
            + "Under one member of each free parent pair choose M+1 distinct unit children, possible since M+1<b, and reflect the choice under its mate. "
            + "The depth-two cost is exactly q−1. At each of the unmarked parents the doubled excess is `(M+2−(M+1))(M+2−(M+2))+2·1=2`. "
            + "Split each fixed double into a free pair at depth three, using g≥1. Extend the marked unit leaf along the marked path and free unit leaves by mirrored children. All depth-three loads are at most one, giving the minimum S+q−1.")),
        Paragraph(Text(
            "The second level alone has capacity b²−b+1 for unit loads with exactly one marked fixed leaf. The difference from N is `(q−2)(b−1)≥0`, so zero level-two cost is independently possible by choosing the marked leaf and (N−1)/2 free pairs. "
            + "The obstruction is the incompatibility of that zero cost with a balanced first level. The exact attaining argument uses M=q²−q≥2. "
            + "The rejection theorem allows any even M≥0. With M=0 an all-fixed alphabet has no free pair in which to split a double and a configuration with exactly one fixed leaf has size one. "
            + "For q=3 the literal trap has N=65, outside the prime-power degree domain of the conditional reflection-field application."))));

    private static DocumentBlock AcceptedSizes() => new DocumentBlock.Section(H("Written proof of the count of accepted sizes"), Blocks(
        Paragraph(Text(
            "For each d≥1, work with digits r in {0,…,b−1} and the literal initial prefix zero. At an ordinary digit, state 0 admits 0,…,M and state 1 admits q−1,…,b−1. Both sets have M+1 choices. "
            + "In states ordered 0,1 their transition counts are `[[g+1,g],[g,g+1]]`: the first allowed digit from state 0 gives successor 0, and the first from state 1 gives successor 1 because (q+q−1) mod 2=1. Successor parity alternates as the digit increases.")),
        Paragraph(Text(
            "At the final digit state 0 admits 1,3,…,M+1, all legal since M+1<b. State 1 admits q−1,q+1,…,b−1, the legal digits at least q−1 with (q+r) odd. "
            + "Each state has g+1 terminal choices. Induction over the d−1 ordinary positions, each with M+1 outgoing digit choices and the same number of remaining accepted strings in either state, gives "
            + "`A_d=(M+1)^(d−1)(M/2+1)`. This counts strings from either starting parity. Sizes use starting parity zero to represent the actual empty prefix.")),
        Paragraph(Text(
            "Legal length-d strings correspond bijectively to 0≤N<bᵈ. Padding a nonempty string with a leading zero from parity zero preserves acceptance by `leading_zero`, since the added ordinary digit is legal and leaves the state zero. "
            + "Zero and even sizes fail the odd final total. The empty scan rejects, so A₀=0. The number of accepted sizes with exactly one significant digit is M/2+1, and for d≥2 the number with exactly d significant digits is "
            + "`A_d−A_{d−1}=M(M+1)^(d−2)(M/2+1)`. The count concerns sizes for a prescribed marked path. Relabelling the fixed children gives a bijection for any other fixed path. "
            + "The size interpretation requires the literal radix, its legal digits and initial state zero. For example, with b=4, q=M=2 the list [0,1] accepts from state 0 but rejects from the raw input 2.")),
        Paragraph(Text(
            "For q=2 the base-four digits [2,3] of eleven pass because 2≤M and the marked-root digit 3 is odd and at most M+1. Its minimum is its baseline 10. "
            + "The digits [3,1] of thirteen fail at the first cutoff 3>M=2, and the exact trap gives baseline 15 and minimum 16."))));
}
