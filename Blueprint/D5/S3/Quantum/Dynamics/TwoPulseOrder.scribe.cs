using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Dynamics;

internal sealed class TwoPulseOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Dynamics/TwoPulseOrder.";
    private static readonly LibraryNoteRef Switch = LibraryNoteRef.Create("D5/L/HilbertOperators/aslanbas2026entangling");

    private static Formula Square(Formula x) => Seq(x, Caret, Grp(D(2)));
    private static Formula Parens(Formula x) => Seq(Open, x, Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact Bloch chords and joint axis and probe optima for two swapped pulses.",
        H("Chapter 11.3 · Comparing the two pulse orders / 比较两种脉冲次序"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-pulse-order-geometry"),
                DeclarationHandle.Create(Prefix + "order_geometry"),
                H("The chord for every pure input / 每个纯态输入的弦长"),
                StatementSource.FromAuthor(ChordFormula()),
                AssessedProvenance.FromRepo(Switch),
                Blocks(
                    Paragraph(Text("In the two paths above, take quaternion axis parameters u and v and real pulse areas α and β. "
                        + "The physical axes are their imaginary parts, each of squared norm one. "
                        + "The lifts and axis dot products use only these parts, so the scalar parts of u and v are arbitrary. "
                        + "The Hamilton lifts A and B use the cosine and sine of the corresponding half-angles, "
                        + "and the unit imaginary axes make both lifts unit quaternions. "
                        + "The solid order acts by P = BA and the swapped order by Q = AB. "
                        + "The relative lift C = P̄Q acts in the input frame, and w is its imaginary part. "
                        + "To compare the endpoints, multiply the swapped-minus-solid output difference "
                        + "by P̄ on the left and Q on the right. This gives Cx − xC with the same norm. "
                        + "Its vector part is twice w cross x, which gives the displayed squared chord for every unit pure x.")),
                    Paragraph(Text("在上面的两条路径中，取四元数轴参数 u、v 和实数脉冲面积 α、β。"
                        + "实际转轴是 u、v 的虚部，各自的模平方为一。提升和轴点积只用到这些虚部，因此 u、v 的实部任意。"
                        + "Hamilton 四元数提升 A、B 由相应半角的余弦和正弦给出，单位虚部保证两者都是单位四元数。实线次序对应 P = BA，"
                        + "交换后的次序对应 Q = AB。相对提升 C = P̄Q 作用在输入坐标系中，w 是它的虚部。"
                        + "从交换次序的输出减去实线次序的输出，再左乘 P̄、右乘 Q，得到同样长度的 Cx − xC。"
                        + "它的向量部分是 w 与 x 的叉积的两倍，因此每个单位纯四元数 x 都满足上式。")),
                    Paragraph(Text("A Bloch-sphere probe x is a pure quaternion of norm one. Its unit norm fixes the coefficient "
                        + "of ‖w‖² in the chord formula. A scalar offset leaves the chord unchanged because scalars commute with both lifts. "
                        + "Purity therefore matters for the exact identification of the zero-chord probes with the two Bloch poles when w is nonzero.")),
                    Paragraph(Text("Bloch 球面上的探针 x 是模为一的纯四元数。单位模确定了弦长公式中 ‖w‖² 的系数。"
                        + "给探针加上实标量不会改变弦长，因为标量与两个提升都可交换。"
                        + "因此当 w 非零时，纯性是将零弦长探针恰好限定为两个 Bloch 轴极的条件。")),
                    Paragraph(Text("The squared norm of Q − P is 4t, where t is the product of the two squared half-angle "
                        + "sines and one minus the squared axis dot product. Since C is unit, the same norm "
                        + "is 2 − 2 Re C. Thus Re C = 1 − 2t, with t in [0, 1]. "
                        + "The maximum squared chord is 16t(1 − t). Exactly the probes perpendicular to w attain it. "
                        + "For w nonzero, the two unit probes along w have zero chord. "
                        + "The lift is +1 exactly when t = 0 and −1 exactly when t = 1. In both cases every chord is zero.")),
                    Paragraph(Text("Q − P 的模平方为 4t，其中 t 是两个半角的正弦平方与"
                        + "「一减两轴点积的平方」之积。C 是单位四元数，故同一模平方又等于 2 − 2 Re C。"
                        + "所以 Re C = 1 − 2t，且 t 在 [0, 1] 内。弦长平方的最大值为 16t(1 − t)，"
                        + "恰在探针垂直于 w 时达到。w 非零时，只有沿 w 正、反方向的两个单位探针使弦长为零。"
                        + "提升为 +1 当且仅当 t = 0，为 −1 当且仅当 t = 1。这两种情形下每个探针的弦长都为零。")),
                    Paragraph(Text("In terms of the inputs, C = +1 exactly when sin(α/2) = 0, sin(β/2) = 0, "
                        + "or the squared axis dot product is one. C = −1 exactly when sin²(α/2) = sin²(β/2) = 1 "
                        + "and the axis dot product is zero. The latter case is two half-turns about perpendicular axes.")),
                    Paragraph(Text("用输入量表示，C = +1 当且仅当 sin(α/2) = 0、sin(β/2) = 0 或两轴点积的平方为一。"
                        + "C = −1 当且仅当 sin²(α/2) = sin²(β/2) = 1 且两轴点积为零，"
                        + "即绕相互垂直的两条轴各转半圈。")),
                    Paragraph(Text("For the perpendicular quarter turns in the figure, the input-frame vector is "
                        + "(−i + j + k)/2. North reaches −j and +i, so its chord has length "),
                        Math(Seq(Sqrt, Grp(D(2)))), Text(". The input (i + j)/√2 is perpendicular to w "
                        + "and attains the maximum length "), Math(Seq(Sqrt, Grp(D(3)))),
                        Text(". At the zero quaternion x = 0 both outputs are zero, so the squared chord is 0. "
                        + "Substituting x = 0 in the unit-probe formula would give 4(3/4 − 0) = 3.")),
                    Paragraph(Text("图中的两次正交四分之一转动给出输入坐标系中的向量 (−i + j + k)/2。"
                        + "北极分别到达 −j 和 +i，所以它的弦长为 "), Math(Seq(Sqrt, Grp(D(2)))),
                        Text("。输入 (i + j)/√2 垂直于 w，达到最大弦长 "),
                        Math(Seq(Sqrt, Grp(D(3)))),
                        Text("。取零四元数 x = 0 时，两个输出均为零，弦长平方为 0。"
                        + "若将 x = 0 代入单位探针公式，则得到 4(3/4 − 0) = 3。")),
                    Paragraph(Text("Equations (19)–(28), (A6) and (A10) of the cited paper give the relative Pauli "
                        + "coefficient, half-trace and corresponding probe dependence for switch concurrence. "
                        + "Its relative order is C̄ under the convention U = A and V = B. "
                        + "Balanced control gives concurrence equal to half the pure-output chord. "
                        + "PositivePauliClockOrder.order_interference_formula gives the orthogonal-axis half-trace "
                        + "in the clock model, with angles ω times the two durations.")),
                    Paragraph(Text("所引论文的式 (19)–(28)、(A6) 和 (A10) 给出了相对 Pauli 系数、半迹"
                        + "及量子开关并发度的相应探针依赖。取 U = A、V = B 时，论文的相对次序对应 C̄。"
                        + "平衡控制下，并发度等于纯态输出弦长的一半。"
                        + "PositivePauliClockOrder.order_interference_formula 给出了时钟模型中正交轴的半迹，"
                        + "两次转角分别为 ω 乘以相应的持续时间。"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("two-pulse-fixed-area-optimum"),
                DeclarationHandle.Create(Prefix + "fixed_area_optimum"),
                H("Choosing the second axis at fixed areas / 固定脉冲面积时选择第二条轴"),
                StatementSource.FromAuthor(FixedAreaFormula()),
                AssessedProvenance.FromRepo(Switch),
                Blocks(
                    Paragraph(Text("Hold both areas and the first axis parameter u fixed. Its imaginary part u.im is a unit axis, "
                        + "and its scalar part is arbitrary. The bound and equality conditions apply to every v with unit imaginary "
                        + "part and arbitrary scalar part, and every unit pure probe x. The optimization thus ranges over the "
                        + "two unit spheres of v.im and x. The feasibility and attainment witnesses can take v to be unit pure. "
                        + "Let λ be the product of the "
                        + "two squared half-angle sines. For any dot value d in [−1, 1], take a unit vector z "
                        + "perpendicular to u.im and choose the second axis v = d(u.im) + √(1 − d²) z. "
                        + "This realizes every t in [0, λ]. The squared chord envelope is the parabola 16t(1 − t), "
                        + "so it peaks at m = min(λ, 1/2) on the feasible interval.")),
                    Paragraph(Text("固定两个脉冲面积和第一条轴的参数 u。其虚部 u.im 是单位轴，实部任意。"
                        + "上界及等号条件适用于虚部为单位向量且实部任意的每个 v，以及每个单位纯探针 x。"
                        + "因此联合优化在 v.im 与 x 的两个单位球面上进行。可行性与最大值的存在性均可取单位纯四元数 v 作为见证。"
                        + "令 λ 为两个半角的正弦平方之积。对 [−1, 1] 内任意点积值 d，取垂直于 u.im 的单位向量 z，再令第二条轴"
                        + " v = d(u.im) + √(1 − d²) z，就能实现 [0, λ] 中的每个 t。弦长平方的上包络线"
                        + "是抛物线 16t(1 − t)，故在可行区间上取峰值的参数为 m = min(λ, 1/2)。")),
                    Paragraph(Text("If λ is zero, all admissible axis–probe pairs are optimal. For 0 < λ ≤ 1/2, the second axis "
                        + "must be perpendicular to the first. For λ > 1/2, the squared axis dot product must "
                        + "equal 1 − 1/(2λ), and the joint maximum squared chord is 4. "
                        + "In either branch with positive λ, the probe must be perpendicular to the relative vector w "
                        + "of the chosen axis pair. These conditions are also sufficient.")),
                    Paragraph(Text("λ 为零时，所有允许的轴与探针对均最优。0 < λ ≤ 1/2 时，第二条轴必须与第一条轴垂直。"
                        + "λ > 1/2 时，两轴点积的平方必须等于 1 − 1/(2λ)，联合最大弦长平方为 4。"
                        + "在 λ 为正的两个分支中，探针还必须垂直于该轴对的相对向量 w。这些条件也是充分的。"))),
                DescribeRole.Theorem))));

    private static Formula ChordFormula()
    {
        var w = F.Id("w");
        var x = F.Id("x");
        var t = F.Id("t");
        var normW = Square(Seq(Vert, Sp, w, Sp, Vert));
        var dot = Square(Parens(Seq(w, Sp, Cdot, Sp, x)));
        return Disp(Seq(Square(F.Id("d")), Parens(x), Sp, Eq, Sp, D(4),
            Parens(Seq(normW, Sp, Minus, Sp, dot)), Sp, Leq, Sp,
            D(1, 6), t, Parens(Seq(D(1), Sp, Minus, Sp, t))));
    }

    private static Formula FixedAreaFormula()
    {
        var m = F.Id("m");
        return Disp(Seq(Operatorname, Grp(F.Id("max")), Underscore, Grp(F.Id("v"), Comma, F.Id("x")),
            Sp, Square(F.Id("d")), Parens(Seq(F.Id("v"), Comma, F.Id("x"))), Sp, Eq, Sp,
            D(1, 6), m, Parens(Seq(D(1), Sp, Minus, Sp, m)), Comma, Sp, m, Sp, Eq, Sp,
            Operatorname, Grp(F.Id("min")), Parens(Seq(LambdaLower, Comma, Frac, Grp(D(1)), Grp(D(2))))));
    }
}
