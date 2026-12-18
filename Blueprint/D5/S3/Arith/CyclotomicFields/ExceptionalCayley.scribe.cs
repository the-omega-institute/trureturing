using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;

internal sealed class ExceptionalCayleyDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/CyclotomicFields/ExceptionalCayley";
    private static readonly LibraryNoteRef Binomial =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/sanna2016lucasvaluation");
    private static readonly LibraryNoteRef Valuation =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/murrusanna2018kregularity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exceptional three-adic Cayley powers and gap centers",
        H("Exceptional three-adic Cayley powers and gap centers"), Blocks(
            Describe.Lean(DescribeId.Create("exceptional-cayley-raw-tower"),
                DeclarationHandle.Create(Gid + ".rawTower_threshold"),
                H("The raw cube tower remembers exactly the initial jump"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Binomial, Valuation),
                Blocks(
                    Paragraph(Text("In the integral quadratic algebra with ω² = a, cubing U+Vω produces the pair (U³+3aUV², V(3U²+aV²)). Starting at (1,1), the first raw cube has odd coefficient 3+a. If 3 divides a, the subsequent real coefficients are one modulo three and the odd coefficients are divisible by three. Each subsequent raw cube multiplies the odd coefficient by three times a unit, giving the exact shifted divisibility threshold at every natural precision, including zero. At a=0 the odd coefficient is 3^(k+1), and at a=−3 it is identically zero.")),
                    Paragraph(Text("The odd coefficient at arbitrary exponent is the fundamental Lucas term with P=2, Q=1−a and discriminant 4a. The ramified Lucas valuation of Sanna assumes coprime nondegenerate sequences. Murru and Sanna cover the nondegenerate case with 3 not dividing Q, including odd coefficients such as fifteen. The signed divisibility formulation includes repeated roots at a=0 and the torsion case a=−3 directly."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exceptional-cayley-orbit-fiber"),
                DeclarationHandle.Create(Gid + ".exceptional_orbit_fiber"),
                H("Primitive fibers of the reduced marked quadratic orbit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Binomial, Valuation),
                Blocks(
                    Paragraph(Text("Fix s≥2 and 3∣a, with 9∤a or s=2. This includes both valuation-one classes a≡3 and a≡6 modulo nine. The original nonsquare statement is the application to a≡6 modulo nine. Put m=3^s, q=3^(s−1) and j=max{k≤s : 3^k divides 3+a}. In the quadratic algebra over each residue ring, the marked generator is 1+ω. Every power has unit real coordinate, and division by it gives the unique slope x of the normalized scalar class 1+xω. The slope of a product is (x+y)/(1+axy), since 3 divides a. Its norm denominator 1−ax² is also a unit. For H=(1+xω)/(1−xω), the trace-square gap from the marked identity baseline four is (H+H⁻¹)²−4=16ax²/(1−ax²)². Denote this gap by G(x), and mark the center C(a)=G(1).")),
                    Paragraph(Text("The exact shifted raw-tower threshold and multiplication by a primitive exponent give the identity criterion at precision q. The order is L=3^(1+max(0,s−1−j)). For any r≡t modulo three, equality of actual slopes at precision 3^k is equivalent to 3^k dividing (3+a)((r−t)/3), using the signed integer quotient. This includes k=0, r=t and a=−3. Multiplication of scalar classes and cancellation of the unit norm prove the relation on the literal quadratic powers.")),
                    Paragraph(Text("Gap equality is equivalent to equality of ax² and ay² at the same precision. Because 3 divides a, G descends from precision m to slope precision q. For a of valuation one, gap equality on a primitive sign branch forces equality of slopes at q by cancelling the unit x+y and the unit part of a. At s=2, q=3, so equality of reduced slopes already follows from the common exponent residue modulo three. The reduced order is three and the two primitive indices are 1 and 2. The signed difference criterion gives injectivity on r=1 modulo three in [0,L). Each image lies in C(a) modulo 3^min(s,j+1). This branch has L/3 elements, the cardinality of that centered coset. The proof divides each centered residue by the coset step to obtain an injective self-map of a finite interval and hence surjectivity. The involution r↦L−r exchanges the two primitive branches and negates the reduced slope. G is even. Each value in the coset has precisely two primitive preimages and all other values have zero.")),
                    Paragraph(Text("The primitive support size 3^(s−min(s,j+1)) recovers min(j,s−1). Saturation begins at j≥s−1, when the primitive support consists of the single center. Counting the high-precision orbit instead can increase the multiplicity."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Normalized steps and marked centers"), Blocks(
                Paragraph(Text("Wenlin Zhang (AlyciaBHZ) authored the original signed raw tower, normalized threshold and center argument. The initial normalized cube congruence y(1+3a)≡3+a modulo 3^n gives 3^n∣y iff 3^n∣3+a, for any signed a and n. For 3 dividing both a and x, the subsequent relation y(1+3ax²)≡x(3+ax²) modulo 3^(n+1) gives 3^(n+1)∣y iff 3^n∣x. These follow by powered coprimality and exact cancellation of three. At n=0 the right sides are automatic. At x=1 and a=6 or a=−3, the latter equivalence can fail for n≥1.")),
                Paragraph(Text("For signed a,b divisible by three and d(1−a)²≡16a, e(1−b)²≡16b modulo 3^n, cross multiplication gives (d−e)(1−a)²(1−b)²≡16(a−b)(1−ab). Unit cancellation proves d≡e iff a≡b at the same precision. In particular C(0)=0 and C(−3)=−3. With a primitive slope x, the rescaling ω′↦xω carries the generator 1+ω′ into its normalized scalar class with coefficient a′=ax². The high lift determines the same a′ modulo m. At saturation the center determines the coefficient modulo m.")),
                Paragraph(Text("Wenlin Zhang reported a historical exact-order doubled-trace replay at precisions 2–8 covering 1,093 exceptional carriers, 448,419 raw powers and 156,128 value/fiber checks. [Original PR #41689](https://github.com/the-omega-institute/trureturing/pull/41689) · [Replay report on #39202](https://github.com/the-omega-institute/trureturing/issues/39202#issuecomment-7509772437)")),
                Paragraph(Text("In the current reduced-model controls at s=4, the coefficients six and fifteen have initial jump depth two and the same valuation-one square class. Their centers 33 and 69 satisfy the respective defining congruences modulo 81 and differ modulo 27. The reduced order is nine and the two primitive cosets are {6,33,60} and {15,42,69}, each value occurring twice. At a=−3 the order is three and the center is 78. At a=24 the depth is three and the primitive coset is the singleton {24}. On the a≡3 side, a=3 has depth one, reduced order 27 and center 12 with coset step nine. The shallow deep-gap zero controls for six and fifteen do not hold uniformly at greater precision. At s=6 their deep histogram is {0↦9,486↦18} in the modular arithmetic controls.")),
                Paragraph(Text("The physical marked even anchor and generator correspondence to this algebraic model, and the physical orbit grouping, remain open. The global deep histogram and the deep-part equality needed for the written 2/3 directed total-variation comparison remain open. The paired-ideal and Chebotarev bridge, and any Wall–Sun–Sun prime evaluation, existence or exclusion, remain open.")))))));
}
