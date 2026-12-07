using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chordal.Reconstruction;

internal sealed class L1JungExactAndCubeGapDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Graph/Chordal/Reconstruction/";
    private const string Main = "L1JungExactAndCubeGap";
    private const string Gap = "L1JungGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The ambient Jung constant of real ℓ₁ is 7/8 in dimensions eight and nine. "
        + "In dimension ten it belongs to [7/8, 25/28]. "
        + "For odd h ≥ 7, dimension 2h admits a cubic improvement over the bound 1 − (h − 1)/(2(h² − h − 1)).",
        H("Ambient Jung constants and cubic gaps in real ℓ₁"),
        Blocks(
            Paragraph(Text("A radius bound r means that every nonempty cloud with pair distances at most one "
                + "admits a center in the whole coordinate space at distance at most r from every site. "
                + "Rescaling gives the ratio of circumradius to diameter for positive diameter. A cloud of diameter zero "
                + "is contained in a ball of radius zero. A ball for any bounded nonempty cloud follows from the same "
                + "finite-cloud bound by intersecting its candidate-center balls in the compact ball about a fixed site.")),
            Result("finite-to-bounded", Gap + "ContactReduction", "jungBound_iff_finiteJungBound",
                "Finite and bounded clouds share every radius bound",
                "Each finite collection of candidate-center balls, together with the ball about the fixed site, has a common point. "
                + "Closed balls in this finite-dimensional space are compact. The finite intersection property gives a center for the full cloud."),
            Result("contact-support", Gap + "ContactReduction", "exists_contacts_at_minimum",
                "Positive contact weights at a minimizing center",
                "The enclosing objective is the maximum of finitely many affine site-sign expressions. A direction strictly "
                + "separating zero from the active signs would decrease the active expressions. The inactive expressions "
                + "have a positive margin. A minimum-support convex representation of zero therefore uses affinely independent "
                + "signs with positive weights summing to one and at most d + 1 contacts.",
                "With the center translated to zero, each chosen sign agrees with every nonzero entry of its site. "
                + "Each coordinate shore has weight 1/2. Evaluating the balanced combination against a contact j "
                + "expresses the radius as a weighted sum of ordered signed site differences. The diameter bound makes "
                + "the weight of j at most 1 − R. The sum of the weighted signed slacks for the other contacts is exactly "
                + "1 − R minus the weight of j."),
            Result("balanced-radius", Gap + "EqualCardinality", "equal_cardinality_radius_bound",
                "A distance-matrix bound for balanced shores",
                "With 2h contacts split h and h by every sign coordinate, uniform weights balance the active signs. "
                + "The radius is at most the mean distance to a coordinatewise median. Write Φ for the sum of these distances, "
                + "T for the sum of unordered pair distances and W for the total length of the gaps that split h and h.",
                "A coordinate gap of length g with smaller shore size s contributes sg to Φ and s(2h − s)g to T. "
                + "Consequently T ≥ (h + 1)Φ − hW and W ≤ Φ/h. Test the distance matrix against the signs of a largest "
                + "balanced gap. Dividing its negative quadratic form by two gives the sum of gap lengths times squared shore "
                + "sign sums, and also twice the distance across the chosen cut minus T.",
                "For odd h every balanced shore has squared sign sum at least one. The chosen shore has squared sum h² "
                + "and its gap has length at least W/d. Thus T + cW ≤ 2h² with c = 1 + (h² − 1)/d. If c ≤ h, the two "
                + "inequalities give R ≤ h²/(h² + c). In dimensions nine and ten with h = 5, these bounds are 75/86 and 125/142."),
            Result("balanced-cubic-comparison", Gap + "EqualCardinality", "equal_cardinality_even_gap",
                "A quadratic saving in the balanced case",
                "For d = 2h and h ≥ 5, the balanced radius is at least 1/(4h²) below 1 − (h − 1)/(2(h² − h − 1)). "
                + "With 2h + 1 contacts and shores of size h and h + 1, deleting a contact in none of the smaller shores "
                + "leaves h contacts on each shore and keeps the remaining signs active."),
            Result("clamping", Gap + "TwoGroupClamping", "two_group_clamping",
                "Opposed distances within and across a contact group",
                "Orient all smaller shores positively. Let A have m contacts, total deficit E, and let t > 0 be a lower "
                + "bound on every contact weight. The signed slack bounds both the diameter deficit and the distance contributed "
                + "by same-sign coordinate pairs. The sum of opposite-sign distances within A is at least m(m − 1)/2 − E/(2t).",
                "In a coordinate with k negative contacts of A, let U and L be the two means in A. Move complementary "
                + "positive values below U up to U and negative values above L down to L. The resulting cross-group "
                + "opposed distance is at least G(k)(U − L), where G(k) = (m − k)(h + 1 − k) + k(h − m + k).",
                "Each displacement is bounded by averaged directed sign violations. Counting the affected opposite-sign "
                + "pairs multiplies a violation by at most m − 1. If G(k) ≥ ρk(m − k) for every nonconstant split and ρ ≥ 0, "
                + "the m(2h + 1 − m) cross-group pairs therefore give an upper bound for "
                + "ρ(m(m − 1)/2 − E/(2t)) − (m − 1)E/(2t)."),
            Result("six-shore-cover", Gap + "DimTenCover", "exists_small_shore_test_group",
                "A clamping test group among eleven labels",
                "Normalize the contact deficits so that every five-label shore has weight one. If the total exceeds five, "
                + "at least six shores are needed to cover. Suppose every pair intersects "
                + "in at least four labels. Two distinct shores have a four-label intersection, and a shore reaching outside "
                + "their union forces that intersection into every shore. This would give repeated sign patterns. Starting "
                + "from a union of size at least seven, at most four additional shores finish the cover.",
                "Every shore in a minimum cover of six has a private label, and the size-five constraint limits the total "
                + "to six or seven. With seven private labels, five cover shores share the four common labels and each adds "
                + "a private label of weight v. The sixth adds two private labels. The total weight makes v exceed 3/4. "
                + "One of the two private labels has weight greater than 1 − v. Take the common labels and the other private "
                + "label. A shore cannot contain both a weight-v private label and the heavier private label. A shore "
                + "containing two weight-v private labels would replace two shores in the cover.",
                "With six private labels, every cover shore omits one of the five common labels. If a shore contains two "
                + "private labels, replacing their cover shores must uncover a common label. Such a label occurs exactly "
                + "twice in the cover, and there is at most one such label since each cover shore omits one common label. "
                + "Every two-private shore therefore uses the same pair and omits that common label. The four other common "
                + "labels have weight at most one and each shore omits at most one of them. If there is no two-private shore, "
                + "the five common labels form a group of weight at most two and each shore omits at most one of them."),
            Result("dimension-ten-upper", Gap + "DimTenBound", "finiteJungBound_ten",
                "The dimension-ten upper bound",
                "A radius above 25/28 forces all shores to have at least five contacts. The balanced or deletion estimates "
                + "rule out a ten-label balanced family. For eleven labels covered by five-label smaller shores, write u = 1 − R "
                + "and λ = 5u − 1/2. The normalized deficits have total greater than five. The clamping group has size five "
                + "with ρ = 21/4, or size four with ρ = 17/3. The bounds λ < 1/28 and t > 1/14 make the clamping lower bound "
                + "strictly exceed the corresponding number of cross-group pairs."),
            Result("sylvester-cloud", Gap + "SylvesterWitness", "exists_sylvester_cloud",
                "The order-eight Sylvester cloud",
                "Delete the constant column of the order-eight Sylvester matrix and divide the remaining entries by eight. "
                + "Every two distinct rows disagree in four coordinates and hence have distance one. Their distances to zero "
                + "are 7/8. Uniform weights on the row signs balance all nonconstant columns, certifying radius at least 7/8 "
                + "at every ambient center. Appending zero coordinates preserves both the diameter and the radius."),
            Result("coordinate-projection", Gap + "BalancedReduction", "of_le",
                "Transferring a Jung bound to fewer coordinates",
                "Embed in the larger space by padding the cloud with zeros. Restricting the resulting center "
                + "to the original coordinates gives a center with weakly smaller distances."),
            Result("dimension-eight-finite", Main, "finiteJungBound_eight_iff",
                "Exact finite-cloud constant in dimension eight",
                "Pad a dimension-eight cloud with a zero coordinate and use the dimension-nine upper bound. "
                + "Dropping that coordinate from the resulting center can only decrease distances. The Sylvester cloud gives the lower bound."),
            Result("dimension-nine-finite", Main, "finiteJungBound_nine_iff",
                "Exact finite-cloud constant in dimension nine",
                "A radius greater than 7/8 would require at least five contacts in each shore of every coordinate. "
                + "The support cardinality is at most ten. Every coordinate therefore splits five and five, contradicting R ≤ 75/86. "
                + "The Sylvester cloud attains 7/8."),
            Result("dimension-eight-bounded", Main, "jungBound_eight_iff",
                "Exact bounded-cloud constant in dimension eight",
                "Compactness extends the upper bound to all bounded clouds, and a finite cloud attains 7/8."),
            Result("dimension-nine-bounded", Main, "jungBound_nine_iff",
                "Exact bounded-cloud constant in dimension nine",
                "Compactness extends the upper bound to all bounded clouds, and a finite cloud attains 7/8."),
            Result("dimension-ten-finite-interval", Main, "finiteJungBound_ten_interval",
                "Finite-cloud bounds in dimension ten",
                "Every finite cloud of diameter at most one has radius at most 25/28. The Sylvester cloud forces "
                + "every admissible radius cap to be at least 7/8, and 25/28 < 17/19."),
            Result("dimension-ten-interval", Main, "jungBound_ten",
                "Bounded-cloud bounds in dimension ten",
                "The finite upper bound extends to all bounded clouds. The Sylvester cloud makes 7/8 a lower bound "
                + "for every admissible radius cap. The upper bound 25/28 is strictly below 17/19."),
            Result("even-cubic-gap", Main, "jungBound_even",
                "A cubic saving for every odd h at least seven",
                "For H = h² − h − 1 and odd h ≥ 7, every bounded cloud of pair diameter at most one has radius at most "
                + "1 − (h − 1)/(2H) − 1/(10h³). A larger radius forces all shores to have size at least h. The balanced "
                + "and deletion estimates reduce the proof to 2h + 1 contacts covered by h-label shores.",
                "Take A to be one smaller shore. Its deficit sum is λ = hu − 1/2, with u = 1 − R. Comparison with the "
                + "deficit on any larger shore bounds k by 2 + Hδ/λ, where δ = u − (h − 1)/(2H). Under the proposed "
                + "radius violation this gives k ≤ h/3, using integrality at h = 7, 9 and 11. The clamping bound with "
                + "ρ = 5/2 + 3/h exceeds the cross-group pair count even after the deficit losses."),
            Result("strong-even-cubic-gap", Main, "jungBound_even_sharp",
                "A larger cubic saving for every odd h at least thirteen",
                "For odd h ≥ 13, the coefficient of 1/h³ can be raised to 1/4. For h from thirteen through twenty-nine, "
                + "the exact rational bounds for the possible split cardinalities give a contradiction to clamping at each odd h. "
                + "For h ≥ 31, the split bound gives k ≤ 2h/5, and ρ = 13/6 + 5/(2h) makes the excess before slack exceed two. "
                + "The two slack terms total less than two."),
            Result("ambient-chordal-transfer", Gap + "ChordalTransfer", "chordal_reconstruction_le_of_ambientJung",
                "A finite ambient Jung bound controls chordal reconstruction",
                "Equip a finite chordal graph with skew gains whose triangle holonomy has norm at most one. "
                + "For a proposed residual cap C, the earlier neighbors of a vertex have candidate potentials at "
                + "pair distances at most C + 1. This follows from the cap on earlier edges and the triangle-holonomy bound.",
                "With ambient Jung cap q in [0, 1), a diameter-(C + 1) cloud has a center at radius at most q(C + 1). "
                + "Taking C = q/(1 − q) makes q(C + 1) equal to C. Ordered residual extension along a reverse "
                + "perfect elimination order gives that cap on every edge."),
            Result("chordal-eight", Main, "chordal_reconstruction_eight",
                "The reconstruction cap in dimension eight",
                "For skew gains on a finite chordal graph with unit triangle-holonomy bound, the ambient cap 7/8 "
                + "gives a potential with edge residual at most 7."),
            Result("chordal-nine", Main, "chordal_reconstruction_nine",
                "The reconstruction cap in dimension nine",
                "In nine coordinates the same ambient cap gives an edge-residual bound of 7."),
            Result("chordal-ten", Main, "chordal_reconstruction_ten",
                "The reconstruction cap in dimension ten",
                "The dimension-ten ambient cap 25/28 gives an edge-residual bound of 25/3."),
            Result("chordal-even", Main, "chordal_reconstruction_even",
                "Reconstruction in even dimensions with odd half-dimension",
                "Let H = h² − h − 1 and let q = 1 − (h − 1)/(2H) − κ/h³. For odd h ≥ 7 choose κ = 1/10. "
                + "For odd h ≥ 13 one can also choose κ = 1/4. The edge-residual bound in dimension 2h is "
                + "q/(1 − q)."))));

    private static DocumentBlock.Describe Result(string id, string module, string declaration, string heading,
        params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Root + module + "." + declaration),
            H(heading), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(paragraphs.Select(text => Paragraph(Text(text))).ToArray()), DescribeRole.Theorem);
}
