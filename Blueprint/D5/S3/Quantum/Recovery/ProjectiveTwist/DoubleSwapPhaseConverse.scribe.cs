using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class DoubleSwapPhaseConverseDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coherent phase reconstruction in the double-swap chart",
        H("Coherent phase reconstruction in the double-swap chart"), Blocks(
            new DocumentBlock.Section(H("Ordered reflected records"), Blocks(
                Paragraph(Text("Wenlin Zhang (AlyciaBHZ) derived the scalar converse, simultaneous sign orbit and affine source exclusion. " +
                    "[Original submission](https://github.com/the-omega-institute/trureturing/pull/41774), " +
                    "[original registration](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7515665494), " +
                    "[registered recovery](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7865202223), " +
                    "[original Lean proof](https://github.com/the-omega-institute/trureturing/blob/78761cdd4d005f249d0f0c6522bf6fef059d706b/D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.lean) and " +
                    "[deposited head](https://github.com/the-omega-institute/trureturing/commit/4061ca770438c46c67c1372d4213985998a8988e).")),
                Paragraph(Text("All scalar quantities are real. The predicate constraints(g,A,B,X,Y) is the conjunction (Y−X)²=AB and g(2(X+Y)−A−B)=2XY. " +
                    "The predicate record(g,A,B,X,Y,c,s,d,t) is c²+s²=1, d²+t²=1, A=2gs², B=2gt², X=g(1−cd−st), Y=g(1−cd+st), all simultaneously. " +
                    "The function phaseAt(c,s,d,t) on Fin 4 assigns (c,s), (c,−s), (d,t), (d,−t) to labels 0,1,2,3 respectively. " +
                    "The within-pair deficits A,B are for (0,1),(2,3), the cross deficit X for (0,2),(1,3), and Y for (0,3),(1,2).")),
                Paragraph(Text("The original forward theorem has only the record premise, with arbitrary real g,A,B,X,Y,c,s,d,t. " +
                    "Subtracting X from Y gives 2gst, so its square equals AB. Also 2(X+Y)−A−B=2g(c−d)² by the two circle identities. " +
                    "The product XY=g²((1−cd)²−s²t²)=g²(c−d)² by s²=1−c² and t²=1−d². " +
                    "These equalities establish both constraints for every record, including zero signal.")))),
            Describe.Lean(DescribeId.Create("double-swap-phase-caps"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.caps"),
                H("All four positive gaps satisfy the antipodal caps"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let g,A,B,X,Y>0 and assume constraints(g,A,B,X,Y). Then A≤2g, B≤2g, X≤2g and Y≤2g. Write L=2g. " +
                        "The first identity and (A−B)²≥0 give |Y−X|≤(A+B)/2. The second gives X(L−Y)=g((A+B)/2−(Y−X)) " +
                        "and Y(L−X)=g((A+B)/2+(Y−X)). Both right sides are nonnegative, so positive X,Y imply Y≤L and X≤L.")),
                    Paragraph(Text("The identities also give (L−A)(L−B)=(L−X−Y)²≥0. The scale identity gives " +
                        "g(4g−A−B)=(L−X)(L−Y)+XY>0 because both cross complements are nonnegative and XY>0. " +
                        "Consequently A+B<2L. If A>L then B<L and the product of complements is negative, a contradiction. The argument with A,B interchanged gives B≤L. " +
                        "Each cap is non-strict, including the within-pair bounds needed to take real complementary roots."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("double-swap-phase-equivalence"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.phase_equivalence"),
                H("The positive gap identities characterize four distinct phases"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For g,A,B,X,Y>0, the constraints hold if and only if there exist real c,s,d,t satisfying the record and injectivity of the labelled phaseAt on Fin 4. " +
                        "The original realization theorem uses these same five positivity assumptions and both constraints, and concludes existence of the record alone.")),
                    Paragraph(Text("For nonnegative a,b with ab=p², take x=0, y=√b if a=0, in which case p=0. " +
                        "If a>0, take x=√a and y=p/x. In both cases x²=a, y²=b, xy=p. " +
                        "With L=2g the imaginary pair has squares A/L and B/L and signed product (Y−X)/L. " +
                        "The real pair has squares 1−A/L and 1−B/L and signed product 1−(X+Y)/L. " +
                        "Both pairs satisfy the square-product identity by the constraints, and all four squares are nonnegative by positivity and the caps. " +
                        "Applying the paired-root construction yields s,t and c,d with exactly these signed products. " +
                        "Adding the corresponding squares gives the unit-circle equations. Multiplication by L and substitution recovers all four literal deficits. " +
                        "The zero-real cases c=0 or d=0 are included, with zero signed real product and no division by a zero root.")),
                    Paragraph(Text("The original record_distinct theorem assumes A,B,X,Y>0 and a record, with g arbitrary real. " +
                        "It yields s≠0, t≠0 and c≠d. A zero s or t would force A=0 or B=0. If c=d, the unit equations imply s²=t². " +
                        "Then s=t gives X=0, while s=−t gives Y=0. The original phases_injective theorem has the identical telescope and concludes " +
                        "injectivity of phaseAt. Within each label pair the nonzero imaginary part separates the two phases. Between pairs the real parts differ. " +
                        "This proves injectivity on the four original labels. Conversely any such record gives the two constraints by the forward calculation."))), DescribeRole.Theorem),
            new DocumentBlock.Section(H("Exact simultaneous sign and conjugation orbit"), Blocks(
                Paragraph(Text("The original Lean theorem orbit_unique has telescope g,A,B,X,Y,c,s,d,t,c′,s′,d′,t′∈ℝ, g>0, " +
                    "record(g,A,B,X,Y,c,s,d,t), record(g,A,B,X,Y,c′,s′,d′,t′). Its conclusion is " +
                    "((c′=c and d′=d) or (c′=−c and d′=−d)) and ((s′=s and t′=t) or (s′=−s and t′=−t)). " +
                    "The four gap values may be zero in this theorem. See Zhang's [original orbit_unique proof](https://github.com/the-omega-institute/trureturing/blob/4061ca770438c46c67c1372d4213985998a8988e/D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.lean).")),
                Paragraph(Text("To prove it, first consider arbitrary real a,b,a′,b′ with a′²=a², b′²=b² and a′b′=ab. Factor " +
                    "(a′−a)(a′+a)=0 and (b′−b)(b′+b)=0. If a=0, also a′=0, and the second factorization gives b′=b or b′=−b, " +
                    "yielding the claimed simultaneous sign even if b=0. If a≠0 and a′=a, the product equation gives a b′=a b and cancellation gives b′=b. " +
                    "If a≠0 and a′=−a, the product equation gives a b′=a(−b), so b′=−b. Thus the two pairs agree or differ by a simultaneous minus sign.")),
                Paragraph(Text("Now cancel 2g≠0 from the two records' within-pair equalities to get s′²=s² and t′²=t². " +
                    "The circle equations then give c′²=c² and d′²=d². Taking Y−X in both records and cancelling 2g gives s′t′=st. " +
                    "Taking X+Y in both records and cancelling 2g gives c′d′=cd. Apply the simultaneous sign argument separately to (c,d) and (s,t). " +
                    "Conversely each of these independent simultaneous sign changes preserves every square and signed product and therefore the record. " +
                    "On the labelled complex phases, imaginary sign change is conjugation, simultaneous real and imaginary sign change is common negation, " +
                    "and their composition changes the real signs alone. When both real coordinates vanish the real sign acts trivially. " +
                    "The statement classifies the record orbit without requiring distinctness or a free group action.")))),
            Describe.Lean(DescribeId.Create("double-swap-subquarter-source-screen"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapPhaseConverse.source_screen"),
                H("A source overlap condition excludes all subquarter errors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For real P,Q,k,δ,A,B assume 0<P<1, 0<Q<1, 0<δ<1/4, A,B>0. Put p=4P²(1−P), q=4Q²(1−Q), " +
                        "X=1−4P²+pk, Y=1−4Q²+qk and g=2δ(1−δ). Assume q(4P²−1)+p(1−4Q²)≥(3/4)p. " +
                        "Then ¬(X>0 and Y>0 and constraints(g,A,B,X,Y)). The statement covers all real k and both overlap orders.")),
                    Paragraph(Text("Both slopes are positive. For k₀=(4P²−1)/p, the hypothesis is Y(k₀)≥3/4 after multiplication by p. " +
                        "In denominator-free form pY−qX=q(4P²−1)+p(1−4Q²). When X>0, qX>0, hence pY>(3/4)p and Y>3/4. " +
                        "But the positive gaps and both constraints imply Y≤2g=4δ(1−δ)<3/4. The strict inequality follows from " +
                        "(1/4−δ)(3/4−δ)>0. This uses the cross cap on Y and requires no within-pair overlap formula, fixed ratio, width relation, chosen root or sign condition on k.")),
                    Paragraph(Text("The frozen DoubleSwapScale.physicalDeficit is D(s,ρ)=1−4s²(1−(1−s)ρ), which expands to the literal affine line. " +
                        "Thus X=D(P,k), Y=D(Q,k). Its physicalResidual is (D(Q,k)−D(P,k))²−D(U,rk)D(V,jk). " +
                        "Where the physical within-pair deficits are A=D(U,rk), B=D(V,jk), residual zero supplies the first constraint. " +
                        "The second constraint is a separate requirement. DoubleSwapScale's fixed-ratio root bound has its own ordered-overlap, width and ratio assumptions. " +
                        "The affine exclusion here has exactly the hypotheses above. [DoubleSwapScale](https://github.com/the-omega-institute/trureturing/blob/b1a8f9a2804aea8935977acc8e53cbb8d449fc4a/D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.lean)"))), DescribeRole.Theorem),
            new DocumentBlock.Section(H("Boundary cases and physical scope"), Blocks(
                Paragraph(Text("Zhang reported 10,608 exact rational records, including 408 zero-real and 88 antipodal cases, and a native scratch fixture on the literal rational Bloch source " +
                    "with P=49/50 and Q=1/2. The generator and fixture are author-reported controls. For these overlaps p=2401/31250, q=1/2, " +
                    "k₀=88800/2401, Y(k₀)=44400/2401, and q(4P²−1)+p(1−4Q²)−(3/4)p=170397/125000.")),
                Paragraph(Text("At g=1, the labelled record (c,s,d,t)=(0,1,3/5,4/5) gives (A,B,X,Y)=(2,32/25,1/5,9/5). " +
                    "Exchanging the two label pairs attains the B cap. Taking (3/5,4/5,−3/5,4/5) gives (32/25,32/25,18/25,2), " +
                    "and changing the sign of t exchanges X and Y to attain the X cap. These are positive-gap rational examples with the indicated antipodal pairs. " +
                    "The tuples (g,A,B,X,Y)=(1,1,1,3,4) and (1,2,2,3,1/2) satisfy respectively the first identity alone and the second identity alone, " +
                    "and each violates a cross cap. Both coupled identities are essential to the estimate.")),
                Paragraph(Text("The remaining physical prerequisites are transport of the actual labelled reflected Bloch or spinor and Gram data into all four literal deficits " +
                    "and both identities, compatibility with the full oriented complex product or Bargmann data in the calibrated gauge, tester stationarity, " +
                    "kernel, weight and norming calibration conditions, and existence of the determinant-one SPD companion with the necessary affine intensities, rank and positivity. " +
                    "The quarter endpoint, sources outside the displayed affine inequality, other chart strata, variable-error classification and general RT remain open here. " +
                    "The equal-overlap Bernstein route belongs to #41789/#45705. The oriented-match continuation belongs to #41810.")))))));
}
