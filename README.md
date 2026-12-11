# 有损储能机群的精确压缩

给定 $n$ 台储能和 $T$ 个时段，这个算法计算保留**全部可行聚合净充放轨迹**所需的最少台数，并直接返回每台虚拟装置的容量和端口。固定 $n,T$ 时，最坏情况下的最小台数恰为

$$
\min\!\left(n,\left\lceil T/2\right\rceil\right).
$$

结论适用于空初态、终端库存自由、充放端口对称、具有共同单期库存保留率 $0<\gamma\le 1/2$ 的独立储能。该范围表示每个时段至少损失一半库存。下界允许替代装置具有任意可行初始库存和非对称端口，前提是仍采用同一保留率和单库存模型。

研究问题来自匿名公开稿 *Storage fleets and standing loss: when a few virtual batteries can replace many* 第 5 节的猜想 7。这里给出数学证明、在实数上检验的 Lean 形式化和使用精确分数的 Python 实现。[中文证明全文](docs/proof.zh-CN.md) · [原始研究稿及版本](https://doi.org/10.5281/zenodo.24981445)

## 为什么台数恰好最少

从 $b_0=0$ 出发递推 $b_j=1+\gamma b_{j-1}$。将每台装置的归一化容量定位到相邻两个节点之间，可以把整条库存轨迹精确分给两个节点。对机群求和得到权重 $W_1,\ldots,W_T$。每段连续正权重从左至右两两配对，落单的节点自成一台。若各段长为 $\ell_k$，输出台数就是 $\sum_k\lceil\ell_k/2\rceil$。

这也是下界。各期最大可达总库存唯一确定 $W$，而一台有效候选只能向一个槽或两个相邻槽贡献非负权重。将正权重放在互不相邻的奇数节点即可达到上面的最坏界。当电热调度的外部约束和目标只通过总净交换使用这些装置时，替换保留外部可行决策集与可达目标值集。[Lean 主定理](StorageTheorem.lean)

## 运行四时段示例

Python 3 标准库即可运行。输入使用整数或引号包围的分数、十进制字符串，可以精确复现结果。

```sh
python algorithm/compress.py algorithm/example.json
```

示例取 $\gamma=1/2$。四台原装置的单位端口均为 1，容量依次为 $1,3/2,7/4,15/8$。输出的最小台数为 **2**，两台的参数 $(E,\rho)$ 分别为 $(5/2,2)$ 和 $(29/8,2)$。[示例输入](algorithm/example.json) · [压缩算法](algorithm/compress.py)

## 复核证明和算法

安装 Elan 和 Python 3 后，在仓库根目录运行以下命令。项目指定 Lean 4.8.0，依赖锁固定到 mathlib v4.8.0 及其对应依赖的提交。

```sh
lake exe cache get
python verify_lean.py
python algorithm/verify.py
python algorithm/check_weights.py
```

| 要检查的结论 | 源码或记录 |
| --- | --- |
| 猜想 7 的全部内部临界点恰为 $b_1,\ldots,b_{T-1}$ | [Critical.lean](Critical.lean) |
| 构造出的设备具有相同的可行净交换轨迹，且台数最少 | [StorageTheorem.lean](StorageTheorem.lean)，声明 `compress_correct` |
| 固定原机群台数的精确最坏界 | [StorageTheorem.lean](StorageTheorem.lean)，声明 `sharp_worst_case` |
| 二分定位及比较次数、逐槽权重计算 | [Search.lean](Search.lean) · [FastWeights.lean](FastWeights.lean) |
| 本次编译的命令、源码 SHA-256、公理依赖及退出码 | [Lean 验证日志](results/lean-checks.json) |
| 750 次支持函数比较、256 种占用模式、万台示例及另 448 组权重检验 | [精确分数测试](results/exact-tests.json) · [权重测试](results/weight-tests.json) |

12 个 Lean 模块均已编译通过，所打印的定理仅依赖 Lean 标准公理。预处理使用 $O(T+n\log(T+1))$ 次算术与比较运算。Lean 核验了二分定位的对数比较界；完整运算界结合 Python 中的线性建表、每台至多两次权重累加以及一次线性配对扫描得到。运行时间还会受有理数位长影响。该研究尚未经同行评审。
